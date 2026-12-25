#!/usr/bin/env node
// Read-only reproduction of 52 lookups in existing immutable RankTree data.
// No predecessor enumeration, transition evaluation, rank generation or Lean call.
import {readFileSync} from "node:fs";
import {resolve,dirname} from "node:path";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";
const HERE=dirname(fileURLToPath(import.meta.url));
const PLAN_SHA="59d7203cf0afb8ea2da9f31a630e74d66a5aa954d44ea03fcc895ac218f12dd7";
const digest=b=>createHash("sha256").update(b).digest("hex");
const planBytes=readFileSync(resolve(HERE,"inputs.json"));
if(digest(planBytes)!==PLAN_SHA)throw Error("input plan digest mismatch");
const plan=JSON.parse(planBytes.toString("utf8"));
if(process.argv.length!==4)throw Error("usage: node lookup_saved_prefixes.mjs RANK_SOURCE_ROOT SAVED_LABELS_FILE");
const sourceRoot=resolve(process.argv[2]);
const readPinned=(path,pin)=>{const b=readFileSync(path);if(b.length!==pin.bytes||digest(b)!==pin.sha256)throw Error("source digest/length mismatch: "+path);return b.toString("utf8");};
readPinned(resolve(sourceRoot,plan.word_code_definition.path),plan.word_code_definition);
const labels=JSON.parse(readPinned(resolve(process.argv[3]),plan.saved_label_file));
const expected=[...plan.saved_prefixes.map(x=>x.join(","))].sort();
if(labels.length!==plan.expected_seed_count)throw Error("seed count mismatch");
for(const row of labels)if(JSON.stringify([...row.prefixes].sort())!==JSON.stringify(expected))throw Error("seed label set mismatch");
const parseSource=function(source){const defs={};for(const line of source.split("\n")){const m=/^def (\w+) : RankTree := (.+)$/.exec(line);if(!m)continue;const body=m[2];const toks=body.match(/\.node|\.empty|[A-Za-z_][A-Za-z_0-9]*|\d+|[\[\],()]/g)||[];if(toks.join("")!==body.replace(/\s/g,""))throw Error("unrecognized syntax "+m[1]);let i=0;const need=t=>{if(toks[i++]!==t)throw Error("expected"+t+"@"+m[1]);};function expr(){const t=toks[i++];if(t==="("){const e=expr();need(")");return e;}if(t===".empty")return {empty:true};if(t===".node"){const pivot=Number(toks[i++]);need("[");const word=[];if(toks[i]!=="]"){while(true){word.push(Number(toks[i++]));if(toks[i]!==",")break;i++;}}need("]");const rank=Number(toks[i++]);const left=expr(),right=expr();return {pivot,word,rank,left,right};}if(/^(leaf|branch)\d+$/.test(t))return {ref:t};throw Error("bad tree token "+t);}const tree=expr();if(i!==toks.length)throw Error("unparsed tail "+m[1]);defs[m[1]]=tree;}return defs;};
const lookup=function(defs,root,word){const key=word.reduce((a,d)=>19*a+d,1);let node={ref:root};const path=[];let budget=200;while(budget--){if(node.ref){const name=node.ref;if(!defs[name])return {word,key,unresolved:name,path};path.push({definition:name});node=defs[name];continue;}if(node.empty)return {word,key,lookup:null,path};path.push({pivot:node.pivot,word:node.word,rank:node.rank});if(key<node.pivot)node=node.left;else if(key>node.pivot)node=node.right;else return {word,key,lookup:JSON.stringify(word)===JSON.stringify(node.word)?node.rank:null,path};}throw Error("path budget");};
const tables=[];
for(const table of plan.tables){
 const rootSource=readPinned(resolve(sourceRoot,table.root_file.path),table.root_file);
 const match=/def ranks : RankTree := (\w+)/.exec(rootSource);
 if(!match||match[1]!==table.root)throw Error("root definition mismatch");
 const defs={};
 for(const pin of table.data_files){
  const parsed=parseSource(readPinned(resolve(sourceRoot,pin.path),pin));
  for(const [name,body] of Object.entries(parsed)){if(Object.hasOwn(defs,name))throw Error("duplicate definition");defs[name]=body;}
 }
 const rows=plan.saved_prefixes.map(word=>lookup(defs,table.root,word));
 if(rows.some(row=>row.unresolved))throw Error("missing visited definition");
 tables.push({id:table.id,namespace:table.namespace,root:table.root,rows});
}
if(tables.some(table=>table.rows.some(row=>row.lookup!==null)))throw Error("original all-none result changed");
process.stdout.write(JSON.stringify({status:"BOUNDED_EXISTING_DATA_LOOKUP_NO_APPLICABLE_RANK",rank_lookups:52,tables,new_inverse_queries:0,new_outgoing_queries:0,native_invocations:0},null,2)+"\n");
