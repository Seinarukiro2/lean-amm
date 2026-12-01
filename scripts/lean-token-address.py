#!/usr/bin/env python3
"""Point the pool at lean-token's address: rewrite the four words of it in LeanAmm/Program.lean.

    scripts/lean-token-address.py <ADDRESS>     then   make

The program knows lean-token by its address, so a build serves one deployment of it.
"""
import pathlib, re, sys

ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"

def decode(address: str) -> bytes:
    number = 0
    for char in address:
        number = number * 58 + ALPHABET.index(char)
    return number.to_bytes(32, "big")

def main() -> None:
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    key = decode(sys.argv[1])
    path = pathlib.Path(__file__).resolve().parent.parent / "LeanAmm" / "Program.lean"
    text = path.read_text()
    for index in range(4):
        word = int.from_bytes(key[8 * index: 8 * index + 8], "little")
        text, count = re.subn(rf"(abbrev LEAN_TOKEN_W{index} : UInt64 := )0x[0-9a-f]+", rf"\g<1>0x{word:016x}", text)
        if count != 1:
            sys.exit(f"LEAN_TOKEN_W{index} is not in {path}")
    path.write_text(text)
    print(f"lean-token is {sys.argv[1]}")

main()
