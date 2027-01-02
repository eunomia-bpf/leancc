"""An `indirectbr` stays unsupported, but its address and destinations
enter the function fingerprint, as do `blockaddress` select arms."""

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K


def canon(text):
    fn, = K.parse_ll(text)
    return K.canon_fn(fn)


BASE = """define void @f(ptr %p) {
entry:
  %addr = select i1 true, ptr blockaddress(@f, %a), ptr blockaddress(@f, %b)
  indirectbr ptr %addr, [label %a, label %b]
a:
  ret void
b:
  ret void
c:
  ret void
}
"""


class IndirectbrFingerprint(unittest.TestCase):
    def test_destination_list_and_address_are_fingerprinted(self):
        self.assertNotEqual(canon(BASE),
                            canon(BASE.replace("[label %a, label %b]",
                                               "[label %a, label %b, label %c]")))
        self.assertNotEqual(canon(BASE),
                            canon(BASE.replace("[label %a, label %b]",
                                               "[label %b, label %a]")))
        self.assertNotEqual(canon(BASE),
                            canon(BASE.replace("indirectbr ptr %addr",
                                               "indirectbr ptr %p")))

    def test_blockaddress_arms_are_fingerprinted(self):
        both_a = BASE.replace("ptr blockaddress(@f, %a), ptr blockaddress(@f, %b)",
                              "ptr blockaddress(@f, %a), ptr blockaddress(@f, %a)")
        self.assertNotEqual(canon(BASE), canon(both_a))
        both_b = BASE.replace("ptr blockaddress(@f, %a), ptr blockaddress(@f, %b)",
                              "ptr blockaddress(@f, %b), ptr blockaddress(@f, %b)")
        self.assertNotEqual(canon(BASE), canon(both_b))

    def test_unmodeled_indirectbr_stays_unsupported(self):
        fn, = K.parse_ll(BASE)
        term = fn["blocks"][0][1][-1]
        self.assertEqual(term["op"], "extram")
        self.assertEqual(term["targets"], ["%a", "%b"])


if __name__ == "__main__":
    unittest.main()
