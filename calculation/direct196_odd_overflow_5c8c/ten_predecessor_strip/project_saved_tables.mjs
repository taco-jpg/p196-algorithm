#!/usr/bin/env node
// Convert only the five retained complete tables. No graph exploration,
// successor evaluation, ordinary trajectory, compiler or checker is run.
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
const pinnedInputs = {
  "4,0": {
    "path": "calculation/direct196_odd_overflow_5c8c/ten_predecessor_strip/result_m4_b0.json",
    "git_blob": "59bff91217b807a87c3d2a9af847d57663526451",
    "sha256": "d69c54f7224d8188b91e5a3cdcaed99844bc96741801fb0b4d40e9dccb86fbad",
    "bytes": 159593
  },
  "4,11": {
    "path": "calculation/direct196_odd_overflow_5c8c/ten_predecessor_strip/result_m4_b11.json",
    "git_blob": "119f8b12cfbdc7e46e809237ff836130f22d9b4a",
    "sha256": "862f3f25f62e139925a5da46fa441834b49da03fa67585669199e593063121d0",
    "bytes": 160963
  },
  "6,11": {
    "path": "calculation/direct196_odd_overflow_5c8c/ten_predecessor_strip/result_m6_b11.json",
    "git_blob": "cefdfb5963b237f8f2b2dc4287f59e82bb733a42",
    "sha256": "6af8081fe9d42c40f74167de333022e9af9b1e29dacf2de92cc6aecdc8805b0d",
    "bytes": 180103
  },
  "7,0": {
    "path": "calculation/direct196_odd_overflow_5c8c/ten_predecessor_strip/result_m7_b0.json",
    "git_blob": "ed145f0df81b83393927bb9b322a71b49106cdcf",
    "sha256": "95f0056a08e5cc85ecf563f5f5a8102a4eb4944facca767596e8ab7cc5601a11",
    "bytes": 174881
  },
  "7,11": {
    "path": "calculation/direct196_odd_overflow_5c8c/ten_predecessor_strip/result_m7_b11.json",
    "git_blob": "5c9b68391015bdfceeb9bdc7ea14aa941899e357",
    "sha256": "911af906acbe77ff25a9b3cf780412190ea4490c4393707c6d32892e5a705a02",
    "bytes": 174881
  }
};
const expectedOutput = "ef57b67e5fdd414fb3b5af2e29a8f8de2dd2834cb7c85cbcf42ddca9113c60c6";
const sha = bytes => crypto.createHash('sha256').update(bytes).digest('hex');
function makeData(inputs){
 const cases=[[4,0],[4,11],[6,11],[7,0],[7,11]];
 const growth=[1,1,0,0,0,0,1,0,1,0];
 const dict=[[]],index=new Map([["[]",0]]),maps={},counts={};
 const demand=(ok,msg)=>{if(!ok)throw Error(msg)};
 function encode(node){
  demand(node.states.length===10&&Number.isInteger(node.route)&&node.route>=0&&node.route<=3,"saved node shape");
  let v=BigInt(node.route);
  for(let j=9;j>=0;j--){const[l,h,d]=node.states[j];demand((l===0||l===1)&&(h===0||h===1)&&Number.isInteger(d)&&d>=0&&d<=9&&(growth[j]!==0||d===0),"saved port bounds");v=v*40n+BigInt(l+2*h+4*d);}
  return v.toString();
 }
 function decode(code){let v=BigInt(code),states=[];for(let j=0;j<10;j++){const p=Number(v%40n);v/=40n;states.push([p%2,Math.floor(p/2)%2,Math.floor(p/4)]);}return{states,route:Number(v)};}
 let occurrences=0;
 for(const[m,b]of cases){const d=inputs[`${m},${b}`];
  demand(d.m===m&&d.b===b&&d.exhausted&&!d.limited&&JSON.stringify(d.growth)===JSON.stringify(growth),"completed exact case");
  const ids={0:-1};counts[`${m},${b}`]=d.stages.map(s=>s.states.length);
  for(const s of d.stages){demand(s.complete,"partial stage");const codes=s.states.map(encode);occurrences+=codes.length;
   for(let j=0;j<codes.length;j++)demand(JSON.stringify(decode(codes[j]))===JSON.stringify(s.states[j]),"node roundtrip");
   demand(new Set(codes).size===codes.length,"duplicate saved node");
   const key=JSON.stringify(codes);let id=index.get(key);
   if(id===undefined){id=dict.length;dict.push(codes);index.set(key,id);}ids[s.width]=id;
  }
  demand(d.stages.at(-1).states.length===0,"terminal frontier is not empty");
  for(let i=1;i<=11;i++)if(ids[i]===undefined){demand(i>d.stages.at(-1).width,"missing interior stage");ids[i]=0;}
  maps[`${m},${b}`]=ids;
 }
 const rows=[],seen=new Map(),rowMaps={},initialTableId=dict.length;
 for(const[m,b]of cases){const d=inputs[`${m},${b}`],ids=maps[`${m},${b}`],rs=[];
  for(let i=0;i<11;i++){const r={start:i===0?initialTableId:ids[i],finish:ids[i+1],fixed:d.fixed.map(p=>i<p.length?p[i]:null),routeActive:i>=2&&i<m+3};
   const key=JSON.stringify(r);let id=seen.get(key);if(id===undefined){id=rows.length;rows.push(r);seen.set(key,id);}rs.push(id);
  }rowMaps[`${m},${b}`]=rs;
 }
 let s=`import P196.Direct196Overflow.AZeroTenLayerModel

/-!
Candidate frontiers projected from the five complete retained empty runs
at55ef5993. These are data, not an oracle: the companion certificate
checks initial inclusion, every original successor, and the empty end.
Packed nodes decode to original Agent107 State values. At positive time
started is true; nongrowth delay is the original sentinel -1.
-/
namespace Direct196Overflow.AZeroTenLayerStrip
set_option autoImplicit false
set_option Elab.async false

def decodePort (growth code : Nat) : FState :=
  ⟨growth,code % 2,(code / 2) % 2,
    if growth = 0 then -1 else Int.ofNat (code / 4),true⟩

def decodeNode (code : Nat) : Node :=
  ⟨[`;
 s+=growth.map((g,j)=>`decodePort ${g} ((code / ${String(40n**BigInt(j))}) % 40)`).join(",\n     ");
 s+=`],\n    code / ${String(40n**10n)}⟩\n\n`;
 s+=`def savedCodes : Nat → List Nat\n`;
 for(let i=0;i<dict.length;i++)s+=`  | ${i} => [`+dict[i].join(",")+`]\n`;
 s+=`  | _ => []\n\n`;
 s+=`def table (id : Nat) : List Node :=\n  if id = ${initialTableId} then [initialNode] else (savedCodes id).map decodeNode\n\n`;
 s+=`def tableId (m b i : Nat) : Nat :=\n  if i = 0 then ${initialTableId} else\n  match m,b with\n`;
 for(const[k,ids]of Object.entries(maps)){const[m,b]=k.split(",");const arr=[initialTableId,...Array.from({length:11},(_,j)=>ids[j+1])];s+=`  | ${m},${b} => (${JSON.stringify(arr)} : List Nat).getD i 0\n`;}
 s+=`  | _,_ => 0\n\n`;
 s+=`def frontier (m b i : Nat) : List Node := table (tableId m b i)\n\nstructure CertificateRow where\n  start : Nat\n  finish : Nat\n  spec : Spec\n  deriving DecidableEq\n\ndef stepRow (m b i : Nat) : CertificateRow :=\n  ⟨tableId m b i,tableId m b (i+1),columnSpec m b i⟩\n\n`;
 s+=`def savedRow : Nat → CertificateRow\n`;
 for(let j=0;j<rows.length;j++){const r=rows[j];s+=`  | ${j} => ⟨${r.start},${r.finish},⟨[${r.fixed.map(x=>x===null?"none":`some ${x}`).join(",")}],${r.routeActive?"true":"false"}⟩⟩\n`;}
 s+=`  | _ => ⟨0,0,⟨[],false⟩⟩\n\n`;
 s+=`def rowId (m b i : Nat) : Nat :=\n  match m,b with\n`;
 for(const[k,ids]of Object.entries(rowMaps)){const[m,b]=k.split(",");s+=`  | ${m},${b} => (${JSON.stringify(ids)} : List Nat).getD i 0\n`;}
 s+=`  | _,_ => 0\n\n`;
 s+=`def checkRow (r : CertificateRow) : Bool :=\n  (table r.start).all fun s =>\n    (nexts r.spec s).all fun t => decide (t ∈ table r.finish)\n\n/-- The small binding check fixes the formulas, table identifiers and\nRoute window for every one of the eleven columns in a case. -/\ndef bindingCheck (m b : Nat) : Bool :=\n  (List.range 11).all fun i =>\n    decide (stepRow m b i = savedRow (rowId m b i) ∧ rowId m b i < ${rows.length})\n\nend Direct196Overflow.AZeroTenLayerStrip\n`;
 return{source:s,projection:{counts,initialTableId,distinct_lists:dict.length,encoded_nodes:dict.reduce((n,x)=>n+x.length,0),saved_node_occurrences:occurrences,closure_rows:rows.length,maps,rowMaps}};
}
const taskRoot = path.resolve(process.argv[2] || '.');
const outputPath = process.argv[3];
const inputs = {};
for (const [key,pin] of Object.entries(pinnedInputs)) {
  const raw = fs.readFileSync(path.join(taskRoot,pin.path));
  if (raw.length !== pin.bytes || sha(raw) !== pin.sha256) throw Error('Input mismatch: '+pin.path);
  inputs[key] = JSON.parse(raw.toString('utf8'));
}
const result = makeData(inputs);
if (sha(result.source) !== expectedOutput) throw Error('Generated Lean data digest mismatch');
if (outputPath) {
  fs.writeFileSync(path.resolve(outputPath),result.source,{flag:'wx'});
}
console.log(JSON.stringify({
  status:'EXACT_SAVED_TABLE_PROJECTION',
  generated_sha256:sha(result.source),
  generated_bytes:Buffer.byteLength(result.source),
  projection:result.projection,
  successor_evaluations:0,
  search_runs:0,
  lean_runs:0,
  acceptance_claimed:false
},null,2));
