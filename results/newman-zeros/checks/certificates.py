"""Rebuild the exact stream and test both checkers, including a planted gap."""
import ast
from pathlib import Path
import resource
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def run(args, *, source=None, dest=None, reject=None):
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    with (source or Path('/dev/null')).open('rb') as fp:
        result = sp.run(args, cwd=HERE, stdin=fp, stdout=dest or sp.PIPE,
                        stderr=sp.PIPE, text=True)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu = after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime
    print(f'{Path(args[0]).name} exit={result.returncode} CPU={cpu:.2f}s '
          f'cumulative peak RSS={after.ru_maxrss} KiB', flush=True)
    if reject:
        if result.returncode != 1 or reject not in result.stderr:
            raise RuntimeError(f'expected rejection {reject!r}, got {result.stderr[-512:]}')
        print(result.stderr.strip().splitlines()[-1])
    elif result.returncode:
        raise RuntimeError(result.stderr[-1024:])
    return result.stdout


def replay(tmp):
    generator, checker = tmp/'direct', tmp/'independent'
    cert = tmp/'certificate'
    for prog in (generator, checker):
        run(['g++', '-std=c++17', '-O2', prog.name+'.cpp', '-lgmpxx', '-lgmp', '-o', prog])
    with cert.open('w') as fp:
        run([generator, 'templates.txt'], dest=fp)
    data = cert.read_bytes()
    py = [sys.executable, '-I', 'check.py', 'templates.txt']
    cpp = [checker, 'templates.txt', cert]
    stats = ast.literal_eval(run(py, source=cert))
    print(stats)
    for key, val in [('base +', 36082), ('base -', 106691), ('cases', 242),
                     ('departure +', 1546), ('departure -', 5360)]:
        if stats[key] != val:
            raise ValueError(key)
    if max(k[1] for k in stats if isinstance(k, tuple) and k[0] == 'depth') != 10:
        raise ValueError('departure depth')
    print(run(cpp), end='')

    # Pass altered bytes directly to the checkers, never to the digest test.
    if not data.startswith(b'+\n+\n-\n1 0 0\n'):
        raise ValueError('missing control vector')
    cert.write_bytes(data.replace(b'-\n1 0 0\n', b'-\n0 0 0\n', 1))
    run(py, source=cert, reject='dependent vectors')
    run(cpp, reject='dependent witnesses')
    # Delete a complete leaf, marker and all three columns.
    prefix, marker, _, _, _, end = data.rsplit(b'\n', 5)
    if marker != b'-' or end:
        raise ValueError('last leaf syntax')
    cert.write_bytes(prefix+b'\n')
    run(py, source=cert, reject='StopIteration')
    run(cpp, reject='missing line')
    print('Both checkers rejected dependence and missing coverage.')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as d:
        replay(Path(d))
