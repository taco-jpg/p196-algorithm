#!/usr/bin/env node
// Reproduce only the existing-tree lookup. No inverse/orbit computation.
import {readFileSync} from "node:fs";
import {resolve,dirname} from "node:path";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";
const here=dirname(fileURLToPath(import.meta.url));
const digest=b=>createHash("sha256").update(b).digest("hex");
const plan=JSON.parse(readFileSync(resolve(here,"inputs.json"),"utf8"));
if(process.argv.length!==3)throw Error("usage: node lookup_residuals.mjs CHECKOUT_OF_PINNED_SOURCES");
const root=resolve(process.argv[2]);
const read=pin=>{const raw=readFileSync(resolve(root,pin.path));if(raw.length!==pin.bytes||digest(raw)!==pin.sha256)throw Error("pin mismatch: "+pin.path);return raw.toString("utf8");};
read(plan.word_code_definition);
const rootSource=read(plan.table.root_file);
const rootName=/def ranks : RankTree := (\w+)/.exec(rootSource)?.[1];
if(rootName!==plan.table.root)throw Error("root mismatch");
const parseSource=function(source){const defs={};for(const line of source.split("\n")){const m=/^def (\w+) : RankTree := (.+)$/.exec(line);if(!m)continue;const body=m[2];const toks=body.match(/\.node|\.empty|[A-Za-z_][A-Za-z_0-9]*|\d+|[\[\],()]/g)||[];if(toks.join("")!==body.replace(/\s/g,""))throw Error("unrecognized syntax "+m[1]);let i=0;const need=t=>{if(toks[i++]!==t)throw Error("expected"+t+"@"+m[1]);};function expr(){const t=toks[i++];if(t==="("){const e=expr();need(")");return e;}if(t===".empty")return {empty:true};if(t===".node"){const pivot=Number(toks[i++]);need("[");const word=[];if(toks[i]!=="]"){while(true){word.push(Number(toks[i++]));if(toks[i]!==",")break;i++;}}need("]");const rank=Number(toks[i++]);const left=expr(),right=expr();return {pivot,word,rank,left,right};}if(/^(leaf|branch)\d+$/.test(t))return {ref:t};throw Error("bad tree token "+t);}const tree=expr();if(i!==toks.length)throw Error("unparsed tail "+m[1]);defs[m[1]]=tree;}return defs;};
const lookup=function(defs,root,word){const key=word.reduce((a,d)=>19*a+d,1);let node={ref:root};const path=[];let budget=200;while(budget--){if(node.ref){const name=node.ref;if(!defs[name])return {word,key,unresolved:name,path};path.push({definition:name});node=defs[name];continue;}if(node.empty)return {word,key,lookup:null,path};path.push({pivot:node.pivot,word:node.word,rank:node.rank});if(key<node.pivot)node=node.left;else if(key>node.pivot)node=node.right;else return {word,key,lookup:JSON.stringify(word)===JSON.stringify(node.word)?node.rank:null,path};}throw Error("path budget");};
const defs={};
for(const pin of plan.table.data_files)for(const [name,body] of Object.entries(parseSource(read(pin)))){
 if(Object.hasOwn(defs,name))throw Error("duplicate definition");defs[name]=body;
}
const rows=plan.six_prefixes.flatMap(p=>Array.from({length:19},(_,z)=>lookup(defs,rootName,[...p,z])));
if(rows.length!==551||rows.some(r=>r.unresolved||r.lookup!==null))throw Error("saved all-none result differs");
const saved=JSON.parse(readFileSync(resolve(here,"lookup_results.json"),"utf8"));
for(let i=0;i<rows.length;i++){
 const expected=saved.rows[i],actual=rows[i];
 if(JSON.stringify(actual.word)!==JSON.stringify(expected.word)||actual.key!==expected.key||actual.lookup!==expected.lookup||
   JSON.stringify(actual.path)!==JSON.stringify(saved.trace_pool[expected.trace]))throw Error("trace differs at "+i);
}
process.stdout.write(JSON.stringify({status:"EXACT_SAVED_LOOKUP_REPRODUCED",lookups:rows.length,inverse_queries:0,orbit_queries:0,native_invocations:0})+"\n");
