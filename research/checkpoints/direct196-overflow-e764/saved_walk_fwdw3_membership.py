#!/usr/bin/env python3
"""Look up only supplied width4/5 walks in the existing verified FwdW3 tree.

No closure or census is generated. The exact CodeTree syntax is parsed and
the existing lookupC branch comparison is reproduced. All tree source pins
and every queried prefix are retained in the result.
"""
import argparse
import gzip
import hashlib
import json
import re
from pathlib import Path

SOURCE_BLOBS={
 "A124W3Data000.lean":"e67df34f67fd8800f7549e0733b242be34324fb2",
 "A124W3Data001.lean":"e8fc3151f65252daa0b29411f66444c55aeef128",
 "A124W3Tree.lean":"46db660016cf59b08212b170d08a1fcf6f1dd273",
}
def read_json(path):
 raw=path.read_bytes()
 return json.loads(gzip.decompress(raw) if path.suffix==".gz" else raw)

def load_tree(directory):
 definitions={};sources={}
 for name,blob in SOURCE_BLOBS.items():
  raw=(directory/name).read_bytes();source=raw.decode()
  sources[name]={"blob":blob,"sha256":hashlib.sha256(raw).hexdigest()}
  for match in re.finditer(r"def (leaf\d+|fset) : CodeTree :=",source):
   tokens=re.findall(r"\(|\)|\.node|\.empty|leaf\d+|\d+",source[match.end():])
   def parse(i):
    token=tokens[i]
    if token=="(":
     value,j=parse(i+1);assert tokens[j]==")";return value,j+1
    if token==".empty":
     return None,i+1
    if token==".node":
     key,rank=int(tokens[i+1]),int(tokens[i+2])
     left,j=parse(i+3);right,j=parse(j)
     return (key,rank,left,right),j
    assert token in definitions,token
    return definitions[token],i+1
   definitions[match.group(1)],_=parse(0)
 tree=definitions["fset"]
 def keys(node):
  return [] if node is None else keys(node[2])+[node[0]]+keys(node[3])
 ordered=keys(tree)
 assert ordered==sorted(set(ordered)) and len(ordered)==4194
 return tree,sources

def lookup(node,code):
 while node is not None:
  key,rank,left,right=node
  if code<key: node=left
  elif key<code: node=right
  else: return rank
 return None

def glue(parts):
 out=list(parts[0])
 for part in parts[1:]:
  assert out[-1]==part[0]
  out+=part[1:]
 return out

def main():
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument("--fset-source-dir",type=Path,default=Path("lean/P196/Agent124ForwardInvariant"))
 p.add_argument("--four-witness",type=Path,required=True)
 p.add_argument("--five-witness",type=Path,required=True)
 p.add_argument("--output",type=Path,default=Path(__file__).with_name("saved_walk_fwdw3_membership.json"))
 args=p.parse_args()
 tree,sources=load_tree(args.fset_source_dir)
 a=read_json(args.four_witness)["parts"]
 b=read_json(args.five_witness)["parts"]
 aw=lambda k:a[k]["words"]
 bw=lambda k:b[k]["words"]
 walks=[
  ("four_entry0",4,glue([aw("lead0"),aw("stem"),aw("tail")])),
  ("four_entry1",4,glue([aw("lead1"),aw("stem"),aw("tail")])),
  ("four_entry2",4,glue([aw("lead2"),aw("tail")])),
  ("four_cycle",4,aw("cycle")),
  ("five_entry0",5,glue([bw("lead0"),bw("tailA")])),
  ("five_entry1",5,glue([bw("lead1"),bw("tailA")])),
  ("five_entry2",5,glue([bw("lead2"),bw("tailB")])),
  ("five_entry3",5,glue([bw("lead3"),bw("tailB")])),
  ("five_cycle",5,bw("cycle")),
 ]
 result={"status":"COMPUTED_SAVED_WALK_LOOKUP; Lean pending","fset_size":4194,
         "fset_sources":sources,"semantics":["Agent124.FwdW3.closed","Agent124.FwdW3.init",
                                            "Agent124.Forward.invariant"],
         "actual_time_applicability":"A backward entry row at index j can be filtered only when target time T satisfies T-j>=100. Cycle rows additionally include the entry offset.",
         "walks":[]}
 for name,width,words in walks:
  queries=[]
  for index,word in enumerate(words):
   assert len(word)==width
   prefix=word[:3];code=1
   for digit in prefix:code=19*code+digit
   rank=lookup(tree,code)
   queries.append({"index":index,"word":word,"prefix":prefix,"code":code,
                   "lookup_rank":rank,"member":rank is not None})
  missing=[q for q in queries if not q["member"]]
  first=missing[0] if missing else None
  edge=None if first is None else {
   "missing_index":first["index"],
   "from_word":None if first["index"]==0 else words[first["index"]-1],
   "missing_word":first["word"],
   "applicable_target_time_at_least":100+first["index"]}
  result["walks"].append({"name":name,"width":width,"edge_count":len(words)-1,
                         "missing_count":len(missing),"first_break":edge,"queries":queries})
 result["query_count"]=sum(len(w["queries"]) for w in result["walks"])
 result["distinct_prefix_count"]=len({tuple(q["prefix"]) for w in result["walks"] for q in w["queries"]})
 result["all_members"]=all(w["missing_count"]==0 for w in result["walks"])
 args.output.write_text(json.dumps(result,indent=2)+"\n")
 print(json.dumps({k:v for k,v in result.items() if k not in ("walks","fset_sources","semantics","actual_time_applicability")}))
 print(json.dumps([{"name":w["name"],"missing_count":w["missing_count"],
                    "first_break":w["first_break"]} for w in result["walks"]]))

if __name__=="__main__":
 main()
