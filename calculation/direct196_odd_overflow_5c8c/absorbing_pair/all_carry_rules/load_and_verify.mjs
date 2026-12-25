import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import {verifySaved} from "./verify_saved.mjs";
import {verifyLoopExit} from "./verify_loop.mjs";
import {rejectReasons} from "./analyze_guarded.mjs";

const args=process.argv.slice(2);
if(args.length!==2)throw Error("Usage: node load_and_verify.mjs COMPLETE_CACHE_JSON REPOSITORY_ROOT");
const root=path.resolve(args[1]),base="calculation/direct196_odd_overflow_5c8c/absorbing_pair/all_carry_rules/";
const digest=s=>crypto.createHash("sha256").update(s).digest("hex");
const read=relative=>{const p=path.resolve(root,relative);if(!p.startsWith(root+path.sep))throw Error("outside repository");return fs.readFileSync(p,"utf8");};
const manifest=JSON.parse(read(base+"manifest.json"));
for(const f of manifest.files)if(digest(read(f.path))!==f.sha256)throw Error("checkpoint hash mismatch: "+f.path);
const cache=JSON.parse(fs.readFileSync(args[0],"utf8"));
if(!Array.isArray(cache)||cache.length!==6082)throw Error("complete cached row count");
const canonical=JSON.stringify([...cache].sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0));
if(digest(canonical)!==manifest.inputs.canonical_complete_cache_sha256)throw Error("canonical cache hash");
const seeds=JSON.parse(read(base+"guarded_seeds.json"));
if(digest(JSON.stringify(seeds))!==manifest.inputs.guarded_seed_sha256)throw Error("seed hash");
const summary=JSON.parse(read(base+"summary.json")),index=JSON.parse(read(base+"certificate_index.json"));
const proofs=index.proof_chunks.flatMap(p=>JSON.parse(read(base+p.path)));
function reconstruct(kind,meta) {
 return index[kind].map(c=>{
  const nodes=[],edges=[];
  for(const chunk of c.chunks)for(const r of JSON.parse(read(base+chunk.path))){
   if(r.index!==nodes.length)throw Error("noncontiguous node indices");nodes.push(r.node);edges.push(r.edges);
  }
  const row=meta.cases.find(x=>x.m===c.m&&x.b===c.b);
  return {...row,nodes,edges,roots:c.roots,reverse_topological_order:c.reverse_topological_order};
 });
}
const guarded={...summary.backward,proofs,cases:reconstruct("guarded",summary.backward)};
const cycles={...summary.continuing,cases:reconstruct("continuing",summary.continuing)};
const graph=verifySaved(cache,seeds,guarded,cycles,rejectReasons);
const loop=verifyLoopExit(JSON.parse(read(base+"mask2_loop_open_mask7_exit.json")),seeds,cache);
console.log(JSON.stringify({graph,loop},null,2));
