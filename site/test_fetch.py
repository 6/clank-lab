"""Offline checks that Zenodo and DOI fetches retry timeouts and dropped connections."""

from http.client import IncompleteRead, RemoteDisconnected
import io
import socket
import ssl
import unittest
from unittest.mock import patch
from urllib.error import HTTPError, URLError

import zenodo

API_URL = "https://zenodo.org/api/records?q=example"
DOI_URL = "https://doi.org/10.5281/zenodo.100"
TIMEOUT = "The read operation timed out"


class Response:
    """A stubbed urlopen response: returns its chunks in order, raising any exception among them."""

    def __init__(self, *chunks, url=API_URL, status=200):
        self.chunks, self.url, self.status = list(chunks), url, status

    def __enter__(self):
        return self

    def __exit__(self, *exc_info):
        return False

    def read(self, size=-1):
        chunk = self.chunks.pop(0) if self.chunks else b""
        if isinstance(chunk, BaseException):
            raise chunk
        return chunk


def http_error(code):
    return HTTPError(API_URL, code, "error", {}, io.BytesIO())


class FetchRetryTest(unittest.TestCase):
    def setUp(self):
        self.sleep = patch("zenodo.time.sleep").start()
        self.stderr = patch("sys.stderr", new_callable=io.StringIO).start()
        self.addCleanup(patch.stopall)

    def opener(self, *responses):
        return patch("zenodo.urlopen", side_effect=responses).start()

    def pauses(self):
        return [call.args[0] for call in self.sleep.call_args_list]

    def test_timeout_then_success(self):
        urlopen = self.opener(TimeoutError(TIMEOUT), Response(b'{"hits": []}'))
        self.assertEqual(zenodo.fetch(API_URL), {"hits": []})
        self.assertEqual(urlopen.call_count, 2)
        self.assertEqual(self.pauses(), [1])
        self.assertEqual(self.stderr.getvalue(), f"Retrying {API_URL} in 1s (1/4) after TimeoutError: {TIMEOUT}\n")

    def test_transient_errors_are_retried(self):
        errors = (socket.timeout("timed out"), URLError(TimeoutError("timed out")),
                  URLError(ConnectionRefusedError(111, "Connection refused")),
                  URLError(socket.gaierror(-3, "Temporary failure in name resolution")),
                  ConnectionResetError(104, "Connection reset by peer"),
                  RemoteDisconnected("Remote end closed connection without response"),
                  IncompleteRead(b"[", 10), http_error(503), http_error(429))
        for error in errors:
            with self.subTest(error=repr(error)), patch("zenodo.urlopen", side_effect=[error, Response(b"[]")]) as urlopen:
                self.assertEqual(zenodo.fetch(API_URL), [])
                self.assertEqual(urlopen.call_count, 2)
        self.assertEqual(self.pauses(), [1] * 8 + [60])
        # Python may add its own warnings to stderr, so count only the retry messages.
        self.assertEqual(self.stderr.getvalue().count("Retrying "), len(errors))

    def test_body_timeout_restarts_request(self):
        urlopen = self.opener(Response(TimeoutError(TIMEOUT)), Response(b"[]"))
        self.assertEqual(zenodo.fetch(API_URL), [])
        self.assertEqual(urlopen.call_count, 2)

    def test_doi_landing_check_retries(self):
        urlopen = self.opener(URLError(TimeoutError("timed out")),
                              RemoteDisconnected("Remote end closed connection without response"),
                              Response(url="https://zenodo.org/records/101"))
        zenodo.fetch(DOI_URL, landing_record=101)
        self.assertEqual(urlopen.call_count, 3)
        self.assertEqual(self.pauses(), [1, 2])

    def test_gives_up_after_five_attempts(self):
        urlopen = self.opener(*[TimeoutError(TIMEOUT)] * 5, Response(b"[]"))
        with self.assertRaisesRegex(TimeoutError, TIMEOUT):
            zenodo.fetch(API_URL)
        self.assertEqual(urlopen.call_count, 5)
        self.assertEqual(self.pauses(), [1, 2, 4, 8])
        self.assertEqual([line.split(" after ")[0] for line in self.stderr.getvalue().splitlines()],
                         [f"Retrying {API_URL} in {2 ** n}s ({n + 1}/4)" for n in range(4)])

    def test_other_errors_fail_at_once(self):
        errors = (http_error(404), http_error(403), URLError("unknown url type: example"),
                  URLError(ssl.SSLCertVerificationError(1, "certificate verify failed")))
        for error in errors:
            with self.subTest(error=repr(error)), patch("zenodo.urlopen", side_effect=[error, Response(b"[]")]) as urlopen:
                with self.assertRaises(type(error)):
                    zenodo.fetch(API_URL)
                self.assertEqual(urlopen.call_count, 1)
        self.assertEqual(self.pauses(), [])
        self.assertEqual(self.stderr.getvalue(), "")


if __name__ == "__main__":
    unittest.main()
