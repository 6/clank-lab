# Reading the Stanford files

The checker uses Python 3.10 or later. Run it from the result directory.

```sh
python3 checks/verify.py mail-cache
```

The two inputs are public octal (base-eight) word listings, each taken from one specific version of a Stanford file. For each file the checker tries the linked Internet Archive capture, the original SAILDART listing and a text rendering, in that order. It authenticates the complete sequence of words from whichever copy it receives. To replay offline, save the listings as `clobor.txt` and `clvali.txt` in the directory passed to the checker. A damaged saved listing fails the check. The output gives five rows in file order, the calendar intervals in local and UTC dates, and the result of the corruption tests.

| Local name | Original listing | Words | SHA-256 of packed words |
| --- | --- | ---: | --- |
| `clobor.txt` | [CLOBOR.MSG, version 2](https://www.saildart.org/CLOBOR.MSG%5BCOM,LSP%5D2_blob) · [Internet Archive](https://web.archive.org/web/20240114235519id_/https://saildart.org/CLOBOR.MSG%5BCOM,LSP%5D2_blob) · [text rendering](https://r.jina.ai/https://www.saildart.org/CLOBOR.MSG%5BCOM,LSP%5D2_blob) | 34,783 | `30ca5ac522696cb462fc4c2109bd2d54684017b1eefef94aba72d4282b891cce` |
| `clvali.txt` | [CLVALI.MSG, version 1](https://www.saildart.org/CLVALI.MSG%5BCOM,LSP%5D1_blob) · [Internet Archive](https://web.archive.org/web/20240115001232id_/https://saildart.org/CLVALI.MSG%5BCOM,LSP%5D1_blob) · [text rendering](https://r.jina.ai/https://www.saildart.org/CLVALI.MSG%5BCOM,LSP%5D1_blob) | 12,136 | `03b470fcace78ba1732871da6553a608984ef6433072d1981223585354f782da` |

`offline.py` downloads nothing. It checks that the word counts, hashes, capture dates and offsets in `verify.py` match these notes. GitHub runs it when this folder changes, and runs `verify.py` only on request.

## Independent reading

Find the listing heading and read the 12-digit octal words after it. Pack pairs as nine big-endian bytes. For a final unpaired word, append four zero bits. Hash these bytes, including the low bit of each source word. Then extract five characters per word by shifting right by 29, 22, 15, 8 and 1 bits and taking the low seven bits. Count from zero, including control characters and padding slots.

The offset counts characters from zero to the first digit inside a message's own `Message-ID: <` field. Read the `From`, `Date` and both `Received` lines in the same header, between the preceding form feed and the first blank line. This excludes quotations in replies. In CLOBOR the November 2 identifiers begin at offsets 61,435 (Kerns) and 66,540 (Moon). Their From fields give the mailboxes `RWK` and `Moon`, respectively, both at `SCRC-STONY-BROOK.ARPA`. The lower Received line records a local Chaosnet transfer to Symbolics’ gateway, SCRC-STONY-BROOK. The upper line records that gateway's TCP transfer to Stanford's SU-AI.ARPA.

To see the four lines printed in the paper, including the complete, unabridged Kerns identifier, run the following command from the result directory. It prints the lines in their original order directly from the authenticated words.

```sh
python3 checks/verify.py mail-cache --show-header
```

Stanford's local November 2 receipt times convert to 00:51:33 and 03:06:55 UTC on November 3, 1984. Verisign timestamps the registration event at 05:00 UTC on March 15, 1985, midnight Eastern Standard Time. Comparing the calendar dates written at Stanford to the registry's March 15 date gives 133 days. Converting both ends to Eastern dates also gives 133 days. Converting both ends to UTC dates gives 132. [Verisign record](https://rdap.verisign.com/com/v1/domain/symbolics.com)

CLOBOR offset 45,296 gives Moon's October 31 shorter spelling and the SCRC-QUABBIN gateway. CLVALI offset 48,394 gives Kerns's November 8 letter, received on November 9. CLOBOR offset 74,773 gives Weinreb's November 16 letter. The program checks the local transfer clock as well as the identifier, sender's address and date, and Stanford receipt in all five records.

The archive directory dates CLOBOR.MSG version 2 to December 23, 1984, and CLVALI.MSG version 1 to November 13, 1984. These are file-version dates. The dates for the letters come from the message headers within the files. In the DART tape specification, a file-start record puts the file data at word 22. The online octal listings begin with that file data, so their offsets exclude the tape header. Gorin’s specification is the file version dated September 4, 1978, with a heading giving November 1972, June 1973 and November 1974. [File directory](https://www.saildart.org/%5BCOM,LSP%5D/toc1.html) · [Archived directory](https://web.archive.org/web/20240112220459id_/https://saildart.org/%5BCOM,LSP%5D/toc1.html) · [DART file-start format](https://www.saildart.org/DART.REG%5BUP%2CDOC%5D7) · [Archived DART specification](https://web.archive.org/web/20240113151842id_/https://saildart.org/DART.REG%5BUP%2CDOC%5D7)

## Corruption controls

For each input the checker changes one source word and drops the last word in separate trials. It then tests three mutations against the field check itself. One changes the first identifier digit, one shifts the expected position by one character, and one replaces the original field label with References while inserting the genuine Message-ID line farther down the same header. A reader searching for the identifier alone would still find that last forgery. Each trial must be rejected for the checker to succeed.

## Further credits

Bruce Guenther Baumgart and the Stanford community made the archive available. R. E. Gorin described the DART tape format. David H. Crocker specified the Message-ID field, and Jon Postel and Joyce Reynolds documented the planned transition to the domain system. [SAILDART archive](https://www.saildart.org/) · [RFC 822](https://www.rfc-editor.org/rfc/rfc822.html) · [RFC 920](https://www.rfc-editor.org/rfc/rfc920.html) · [RFC 921](https://www.rfc-editor.org/rfc/rfc921.html)

The two November 2 observations come from Robert W. Kerns and David A. Moon. Daniel L. Weinreb's later letter supplies another comparison. Charles Hornig described Symbolics' registration status on April 26, 1985, and Kevin Murphy later discussed that letter. Frédéric Cambus documented the NORDU.NET omission in the December 1987 summary. [Hornig's letter](https://marc.info/?l=namedroppers&m=95837667426388&q=mbox) · [Murphy’s February account](https://domainincite.com/29-maybe-we-should-go-back-to-arpa) · [His March article](https://www.theregister.com/on-prem/2010/03/15/com-celebrates-25th-birthday/773881) · [Cambus's analysis](https://www.cambus.net/oldest-domains-in-the-com-net-and-org-tlds/)
