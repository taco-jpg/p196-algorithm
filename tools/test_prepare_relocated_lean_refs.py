import unittest
from pathlib import Path
from unittest.mock import Mock, patch

import prepare_relocated_lean_refs as p


class PrepareRelocatedTests(unittest.TestCase):
    head="a"*40
    retained="b"*40
    root=Path("/fixture")

    def git(self,_root,*args):
        if args[:2]==("rev-parse","--verify"):
            return (self.head+"\n").encode()
        if args==("rev-parse","--is-shallow-repository"):
            return b"true\n"
        raise AssertionError(args)

    def test_already_ancestor_never_fetches(self):
        fetch=Mock()
        with patch.object(p.files,"git",self.git),patch.object(p,"ancestor",return_value=True):
            self.assertEqual(p.prepare_ancestry(self.root,{self.retained},False,fetch),0)
        fetch.assert_not_called()

    def test_shallow_exact_head_deepens_until_ancestry_verified(self):
        fetch=Mock()
        with patch.object(p.files,"git",self.git),patch.object(p,"ancestor",side_effect=[False,False,True]):
            self.assertEqual(p.prepare_ancestry(self.root,{self.retained},True,fetch),20)
        self.assertEqual([c.args for c in fetch.call_args_list],[
            (self.root,"--deepen=4","--filter=blob:none","origin",self.head),
            (self.root,"--deepen=16","--filter=blob:none","origin",self.head)])

    def test_nonancestor_without_fetch_permission_fails(self):
        fetch=Mock()
        with patch.object(p.files,"git",self.git),patch.object(p,"ancestor",return_value=False):
            with self.assertRaises(ValueError):
                p.prepare_ancestry(self.root,{self.retained},False,fetch)
        fetch.assert_not_called()

    def test_bounded_deepening_does_not_accept_unrelated_commit(self):
        fetch=Mock()
        with patch.object(p.files,"git",self.git),patch.object(p,"ancestor",return_value=False):
            with self.assertRaisesRegex(ValueError,"bounded deepening"):
                p.prepare_ancestry(self.root,{self.retained},True,fetch)
        self.assertEqual(fetch.call_count,len(p.DEEPEN_STEPS))
        self.assertTrue(all(c.args[-1]==self.head for c in fetch.call_args_list))

    def test_full_history_nonancestor_never_fetches(self):
        def git(root,*args):
            if args==("rev-parse","--is-shallow-repository"):
                return b"false\n"
            return self.git(root,*args)
        fetch=Mock()
        with patch.object(p.files,"git",git),patch.object(p,"ancestor",return_value=False):
            with self.assertRaisesRegex(ValueError,"not an ancestor"):
                p.prepare_ancestry(self.root,{self.retained},True,fetch)
        fetch.assert_not_called()

    def test_exact_paths_and_differing_historical_pin(self):
        old="lean/P196/Old/Basic.lean"
        moves={old:{"retained_sha256":"a"*64}}
        doc={"source_commit":self.retained,"source_files":{old:{"sha256":"b"*64}},
             "unrelated":old+".bak"}
        self.assertEqual(set(p.references(doc,moves)),{old})
        self.assertEqual(set(p.explicit_pins(doc,moves)),{(self.retained,old)})
        doc["source_files"][old]["sha256"]="a"*64
        self.assertEqual(list(p.explicit_pins(doc,moves)),[])
