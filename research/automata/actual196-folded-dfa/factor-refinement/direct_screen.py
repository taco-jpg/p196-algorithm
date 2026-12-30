"""Search short valid words in the same acceptance cells as actual-196 terms."""
from collections import defaultdict
import mmap
import struct

from exchange import palindrome_distance
from suffix_search import actual, equality_run


def screen(path, pairs=4, depth=60, limit=96):
    tested=0
    proofs=[]
    with path.open("rb") as file, mmap.mmap(file.fileno(),0,access=mmap.ACCESS_READ) as matrix:
        targets=defaultdict(dict)
        for index,word in enumerate(actual[:126]):
            q,center=equality_run(matrix,word)
            targets[q].setdefault(center,index)

        def walk(q,prefix):
            nonlocal tested
            for center,index in sorted(targets.get(q,{}).items()):
                if not prefix and center<"C":
                    continue
                tested+=1
                word=prefix+center
                d=palindrome_distance(word,depth)
                if d:
                    proofs.append(f"{index} {d-1} {word}")
                    # The new trie isolates this entire pair prefix.
                    if len(proofs)>=limit:
                        return True
                    if prefix:
                        break
            if len(prefix)==pairs:
                return False
            for x in range(0 if prefix else 1,19):
                offset=4*(19*q+x)
                r=struct.unpack_from("<I",matrix,offset)[0]
                if walk(r,prefix+chr(97+x)):
                    return True
            return False

        truncated=walk(0,"")
        return proofs,tested,truncated
