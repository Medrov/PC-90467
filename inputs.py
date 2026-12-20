"""Fetch only the three required, hash-checked files from Zhang and Cui."""

import io
import hashlib
from pathlib import Path
import sys
import urllib.request
from zipfile import ZipFile

COMMIT = "46fb8101b53e1afd334449a278a943021c31a802"
URL = "https://codeload.github.com/DelicateNorman/standing-wave-existence/zip/" + COMMIT
EXPECTED = {
    "kernel.py": "ca0d6ecba861a59a97ea6d226ff7f94f21de3dd7131fb345a3667225dc809497",
    "field.py": "4566f567bf3fafa0f2dde8caf0929976950c384d3b5db01fc69f4c8ac0c6c976",
    "prefix.py": "ecec4db356c40fe70e94595f1f4a993bc8030e0aec2a9aadb43be7f45b256b31",
}
HERE = Path(__file__).resolve().parent
DIR = HERE / "upstream"


def checked(name, data):
    if hashlib.sha256(data).hexdigest() != EXPECTED[name]:
        raise RuntimeError("digest mismatch: " + name)
    return data


def setup():
    if not __debug__:
        raise RuntimeError("Run without -O. Assertions are required.")
    for name in EXPECTED:
        checked(name, (DIR / name).read_bytes())
    sys.path.insert(0, str(DIR))


if __name__ == "__main__":
    if len(sys.argv) > 1:
        archive = Path(sys.argv[1]).read_bytes()
    else:
        with urllib.request.urlopen(URL, timeout=120) as conn:
            archive = conn.read()
    with ZipFile(io.BytesIO(archive)) as f:
        DIR.mkdir(exist_ok=True)
        for name in EXPECTED:
            data = f.read(f"standing-wave-existence-{COMMIT}/{name}")
            (DIR / name).write_bytes(checked(name, data))
    setup()
    print("Verified", COMMIT, *EXPECTED)
