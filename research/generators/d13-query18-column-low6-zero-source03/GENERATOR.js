function generateThirteenSixEighteenLowSixZero(c,prior,acceptance,hashText){
"use strict";
const NS="UniformSixRelaxationProbe.ThirteenSixEighteenTurn";
const PREFIX="P196.UniformSixRelaxationProbe.";
const EXPECTED_WORD=[13,6,14,9,0,0,0,7,15,5,11,4,8,12,5,15,11,6];
const INPUTS={
 trace:{blob:"5f79c7853c976db12e3734e6496b903a05587595",sha256:"90bf156b8c7839571af517572bf7e0778b9b416c02acbc330214bf55a2081fe4",bytes:414212},
 prior_generation:{blob:"42b319c20d17c9c1e5264f422ba42040af77bbe3",sha256:"ea16605d3b86f60b68e2703579a44e7adc521e09acd8b5194460a897cb810550",bytes:4842551},
 foundation:{blob:"137950720d83b5a8118d27bec3412cc0942f92d4",sha256:"dede28f4f1089fb98edfe95bd003527a1ac3b63e76df5cdd2a9aca2cc5203b10",bytes:2652}
};
const ACCEPTED_BINDINGS=[
  {
    "module": "P196.UniformSixRelaxationProbe.ThirteenSixEighteenRules",
    "source": {
      "blob": "137950720d83b5a8118d27bec3412cc0942f92d4",
      "sha256": "dede28f4f1089fb98edfe95bd003527a1ac3b63e76df5cdd2a9aca2cc5203b10",
      "bytes": 2652
    },
    "audit": {
      "blob": "bb3af5d1b49539b935efee101ba046a82a4393f3",
      "sha256": "5043d937e3dfc735a63331a9f0301289ef74af3961fa9ac55e55f3e7ba1648f7",
      "bytes": 140
    },
    "role": "foundation"
  },
  {
    "module": "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part000",
    "source": {
      "blob": "737dea785e6ec87f55d597a7c98b16f3ff6dd229",
      "sha256": "5ce9b2bbe74f35bd29814251e1dd3b7f9095a5c581aa2b70f972cd2acb894729",
      "bytes": 18928
    },
    "audit": {
      "blob": "6e3cb2973acbef85a1354141bbd148b129507d3e",
      "sha256": "85c19d528cf2466dbe5114be4e1a4ba27b17b457ad1d9efc63ba430278223e11",
      "bytes": 5513
    },
    "role": "support",
    "range": [
      0,
      64
    ]
  },
  {
    "module": "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part001",
    "source": {
      "blob": "d6400a79dbd53770b8dae7c25ff5fabd5cc36a5d",
      "sha256": "bceaa7114396d60fc837fbcd82b8a1d46b81eff5a4597e69fba2bac81cc137e1",
      "bytes": 19930
    },
    "audit": {
      "blob": "a01f39727a38f0c081df22b017cf7396368f159f",
      "sha256": "87f7fa28e49ae10faef0d7dd0e3b8cc0622f76b2cfcd22f82a1c31ecff45eccb",
      "bytes": 5513
    },
    "role": "support",
    "range": [
      64,
      128
    ]
  },
  {
    "module": "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part002",
    "source": {
      "blob": "fe103830d506f9174ea812723ab15b68d21f0458",
      "sha256": "cb3575d56416bc84d988304bdae628d466773ebb1daf183c415ad6365f644347",
      "bytes": 19975
    },
    "audit": {
      "blob": "52e6daf3f23d34fc7a419d08de3304d0db016e6f",
      "sha256": "7a60c53422eb65b7e514bae3bb34d1e06c26c5bed86a191a037a4a41fd01ff0b",
      "bytes": 5513
    },
    "role": "support",
    "range": [
      128,
      192
    ]
  },
  {
    "module": "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part003",
    "source": {
      "blob": "2fd874cbfa051c94a7d8a02946dcce574b4038fb",
      "sha256": "94e3cfa1a7eb65a356c41cad5666913b669d4a7d0b6a6c5251227e379fc8bdd8",
      "bytes": 19876
    },
    "audit": {
      "blob": "59dfb2c11d6afa2451d39d7284e79695752c2129",
      "sha256": "6a0eccbe6df70c28a69a92ee0162d04a1f1c21ca9438121bd0718c82e12bd5d6",
      "bytes": 5513
    },
    "role": "support",
    "range": [
      192,
      256
    ]
  },
  {
    "module": "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part004",
    "source": {
      "blob": "5807352dcec0bb0394a7d23da6b73fd589834493",
      "sha256": "e9e6a3e340abce1477544a3158fc6f224f6b96605c7ebfc35149a4bb591fd221",
      "bytes": 20302
    },
    "audit": {
      "blob": "664c1d41944fcf8a9eb4b1ce5d5a30d68da61dff",
      "sha256": "3a90548f104c7f7e62df00930c09d1740112b5ce7f60d6713eb76517f6b30289",
      "bytes": 5513
    },
    "role": "support",
    "range": [
      256,
      320
    ]
  },
  {
    "module": "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part005",
    "source": {
      "blob": "feb86dfcca62eed69fd9addef8bc6f5a153148a2",
      "sha256": "f4cc4ce378cdbca690f5d9c177e9cedb2c47225c172e403d659d30d52fa7f6a9",
      "bytes": 19723
    },
    "audit": {
      "blob": "7a0562e306c70373f45c6fdd8058a230b94ede6e",
      "sha256": "0a24ba514f6d6dd47e397fdc81a117077e799f570d52abd9c2df4cc6ac7bd7b5",
      "bytes": 5513
    },
    "role": "support",
    "range": [
      320,
      384
    ]
  },
  {
    "module": "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part006",
    "source": {
      "blob": "b25c9e4a16c56f57f19002a8078f8ee407a9dc24",
      "sha256": "df43c7c25275051eab93a498c9de9aee93a9699573bab7040924d70be104c1e6",
      "bytes": 20773
    },
    "audit": {
      "blob": "708f7cd017fdcd233a23a138a1681193deb49ae6",
      "sha256": "7330570c99a206a65e2708a939c7115538e9e584f5ce41759ebcf904a1aa1291",
      "bytes": 5513
    },
    "role": "support",
    "range": [
      384,
      448
    ]
  },
  {
    "module": "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part007",
    "source": {
      "blob": "5c08478f3d530813d15d5d8661a15ed7749af17f",
      "sha256": "0613a91d38bc214366d68bdd65458d8d1b535d4962ca4b55d394daf81aa4519a",
      "bytes": 18339
    },
    "audit": {
      "blob": "969d9b630d8745d1bb65e55385ee8fd13d2d3f69",
      "sha256": "83a2e887d1a0f26b03ce264a29161225edeaa2636ec28da92c6baa2223d50883",
      "bytes": 4663
    },
    "role": "support",
    "range": [
      448,
      502
    ]
  }
];
const fail=message=>{throw Error(message);};
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const check=(test,message)=>{if(!test)fail(message);};
const nat=n=>Number.isSafeInteger(n)&&n>=0;
const sha256=s=>typeof s==="string"&&/^[0-9a-f]{64}$/.test(s);
const blob=s=>typeof s==="string"&&/^[0-9a-f]{40}$/.test(s);
function pin(p,label){
 check(p&&blob(p.blob)&&sha256(p.sha256)&&nat(p.bytes),label+" exact immutable identity");
}
function samePin(a,b,label){
 pin(a,label);check(a.blob===b.blob&&a.sha256===b.sha256&&a.bytes===b.bytes,label+" pinned bytes");
}
function textMatches(raw,p,label){
 check(typeof raw==="string",label+" text");
 const h=hashText(raw);check(h.sha256===p.sha256&&h.bytes===p.bytes,label+" text identity");
}
function expectedEndpoints(b){
 if(b.role==="foundation")return [NS+".highs_forced"];
 return Array.from({length:b.range[1]-b.range[0]},(_,k)=>NS+".Certificate.step_"+String(k+b.range[0]).padStart(3,"0"));
}
function validateAcceptance(bundle){
 check(bundle&&bundle.status==="ACTUAL_ACCEPTED_SOURCE_OBJECT_RECEIPTS_REVIEWED","original native acceptance is required");
 check(Array.isArray(bundle.accepted_entries)&&bundle.accepted_entries.length===9,"nine exact accepted prerequisite entries");
 const byModule=new Map();
 for(const e of bundle.accepted_entries){check(e&&typeof e.module==="string"&&!byModule.has(e.module),"unique accepted module");byModule.set(e.module,e);}
 const selected=[];
 for(const b of ACCEPTED_BINDINGS){
  const e=byModule.get(b.module),names=expectedEndpoints(b);
  check(e&&e.schema==="p196.original-accepted-source-object-entry.v1"&&e.status===bundle.status,"canonical accepted entry "+b.module);
  check(e.source_commit==="57b38ce2437afc231edac6208863d308dc1129cc","original native source commit "+b.module);
  check(blob(e.receipt_commit)&&nat(e.run_id)&&e.run_id>0&&nat(e.job_id)&&e.job_id>0&&e.run_attempt===1,"original receipt/run/job "+b.module);
  check(e.master_status==="passed"||(e.master_status==="failed"&&e.selected_completed_prefix===true),"qualified original master "+b.module);
  check(equal(e.selector,["targets",b.module]),"original target selector "+b.module);
  samePin(e.source,b.source,"accepted source "+b.module);
  const stem=b.module.replaceAll(".","/");
  check(e.source.path==="sources/"+stem+".lean"&&typeof e.source.original_path==="string","source paths "+b.module);
  check(e.object&&e.object.path==="lib/"+stem+".olean"&&typeof e.object.original_path==="string"&&sha256(e.object.sha256)&&nat(e.object.bytes)&&e.object.bytes>0,"accepted object "+b.module);
  pin(e.object.encoded,"original encoded object "+b.module);
  check(sha256(e.object.gzip_sha256)&&nat(e.object.gzip_bytes)&&e.object.gzip_bytes>0,"original gzip identity "+b.module);
  check(equal(e.endpoints,names),"exact endpoint names "+b.module);
  check(e.axioms&&e.build_axioms&&equal(Object.keys(e.axioms).sort(),names.slice().sort())&&equal(Object.keys(e.build_axioms).sort(),names.slice().sort()),"complete endpoint axiom maps "+b.module);
  for(const n of names){
   const a=e.axioms[n],z=e.build_axioms[n];
   check(Array.isArray(a)&&Array.isArray(z)&&equal(a,z)&&new Set(a).size===a.length&&a.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)),"kernel axiom audit "+n);
  }
  check(e.build_exit_code===0&&e.replay_exit_code===0&&e.endpoint_audit_exit_code===0,"three original successful exits "+b.module);
  for(const k of ["source_unchanged","object_unchanged_after_replay","object_unchanged","strict_object_and_replayed_object_identical","object_bytes_locally_rehashed"])check(e[k]===true,"same original source/object "+k+" "+b.module);
  check(e.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&e.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&e.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f","fixed original verifier "+b.module);
  check(e.original_raw&&typeof e.original_raw==="object","raw evidence map "+b.module);
  for(const k of ["master","target","pins","publication","sidecar","audit_source","strict_log","replay_log","audit_log","strict_action","replay_action","audit_action"])pin(e.original_raw[k],"original "+k+" "+b.module);
  samePin(e.original_raw.audit_source,b.audit,"exact imported audit "+b.module);
  pin(e.original_byte_intake,"original byte receipt "+b.module);
  const v=e.byte_verification;
  check(v&&v.status==="PASS"&&v.module===b.module&&v.source_commit===e.source_commit&&v.receipt_commit===e.receipt_commit&&v.run_id===e.run_id&&v.job_id===e.job_id&&v.run_attempt===1,"original byte verification "+b.module);
  samePin(v.source,b.source,"byte source "+b.module);
  check(v.object&&v.object.sha256===e.object.sha256&&v.object.bytes===e.object.bytes,"byte object "+b.module);
  samePin(v.encoded,e.object.encoded,"byte carrier "+b.module);
  check(v.gzip&&v.gzip.sha256===e.object.gzip_sha256&&v.gzip.bytes===e.object.gzip_bytes&&v.original_publication_roundtrip_agrees===true,"byte roundtrip "+b.module);
  check(v.new_object_decodes===1&&v.old_object_decodes===0&&v.compiler_calls===0&&v.checker_calls===0&&v.replay_calls===0&&v.query_calls===0,"sole original byte verification "+b.module);
  selected.push({module:b.module,source:b.source,audit:b.audit,endpoints:names,object:{sha256:e.object.sha256,bytes:e.object.bytes},source_commit:e.source_commit,receipt_commit:e.receipt_commit,run_id:e.run_id,job_id:e.job_id,master_status:e.master_status,selected_completed_prefix:e.selected_completed_prefix,original_raw:e.original_raw,original_byte_intake:e.original_byte_intake});
 }
 check(selected.reduce((s,e)=>s+e.endpoints.length,0)===503,"nine prerequisites/503 actual audited endpoints");
 return selected;
}
const accepted=validateAcceptance(acceptance);
check(c&&c.schema==="p196-thirteen-six-eighteen-low-six-zero-stencil-search-v1"&&c.status==="UNSAT_FINITE_SEARCH_PENDING_LEAN","exact saved diagnostic schema");
check(equal(c.observed,{coefficients:EXPECTED_WORD,depth:1,one_inlet:{row:6,depth:1,value:0},other_source_ports_free:true}),"eighteen coefficients and one inlet only");
check(equal(c.required_laws,{source_rows:17,last_source_row:16,source_coefficient_bound:18,source_port_bound:1,low_depth:[1,5],high_depth:[1,6],even_update_depth:[1,6],odd_update_depth:[1,6],terminal_row:17,terminal_ports_free:true}),"literal-depth Rules law horizon");
check(c.witness===null&&c.cutoff===null&&c.all_node_propagations_recorded===true&&c.hidden_period_assumed===false&&c.lean_verified===false&&c.physical_realization_claimed===false,"complete original nonrealization scope");
check(c.counts&&c.counts.variables===346&&c.counts.constraints===289&&c.counts.nodes===203&&c.counts.reductions===3835&&c.counts.recorded_reductions===3835,"original trace counts");
check(Array.isArray(c.vars)&&c.vars.length===346&&Array.isArray(c.initial)&&c.initial.length===346&&Array.isArray(c.constraints)&&c.constraints.length===289&&Array.isArray(c.nodes)&&c.nodes.length===203,"complete saved arrays");
const expectedVars=[];
for(let i=0;i<=16;i++){
 for(let d=1;d<=7;d++)expectedVars.push({kind:"A",i,d,max:18});
 for(let d=1;d<=6;d++)expectedVars.push({kind:"L",i,d,max:1});
 for(let d=0;d<=6;d++)expectedVars.push({kind:"H",i,d,max:1});
}
for(let d=1;d<=6;d++)expectedVars.push({kind:"A",i:17,d,max:18});
check(equal(c.vars,expectedVars),"exact source variables and terminal coefficients");
const ids=new Map(c.vars.map((v,id)=>[v.kind+":"+v.i+":"+v.d,id]));
const idOf=(kind,i,d)=>{const id=ids.get(kind+":"+i+":"+d);check(id!==undefined,"fixed law variable");return id;};
const expectedConstraints=[];
for(let i=0;i<=16;i++){
 for(let d=1;d<=5;d++)expectedConstraints.push({type:"low",i,d,vars:[idOf("A",i,d+1),idOf("L",i,d+1),idOf("L",i,d)]});
 for(let d=1;d<=6;d++){
  expectedConstraints.push({type:"high",i,d,vars:[idOf("A",i,d),idOf("H",i,d-1),idOf("H",i,d)]});
  if(i%2===0)expectedConstraints.push({type:"even",i,d,vars:[idOf("A",i,d),idOf("L",i,d),idOf("A",i,d+1),idOf("H",i,d),idOf("A",i+1,d)]});
  else expectedConstraints.push({type:"odd",i,d,vars:[idOf("A",i,d),idOf("L",i,d),idOf("H",i,d-1),idOf("A",i+1,d)]});
 }
}
check(equal(c.constraints,expectedConstraints),"all 289 recorded law identities, indices, slots and parity");
function vals(mask){const a=[];for(let i=0;i<19;i++)if(mask&(1<<i))a.push(i);return a;}
const full=v=>(1<<(c.vars[v].max+1))-1;
const validMask=(mask,v)=>nat(mask)&&mask<=full(v)&&(mask&full(v))===mask;
const subset=(a,b)=>(a&b)===a;
const records=[],proofNodes=new Array(203),initialDomains=[],initialMaps=[];
let observations=0;
for(let variable=0;variable<346;variable++){
 const v=c.vars[variable],reason=c.initial[variable];let expected,mask;
 if(v.kind==="A"&&v.d===1){expected={reason:"Values",value:EXPECTED_WORD[v.i]};mask=1<<EXPECTED_WORD[v.i];observations++;}
 else if(v.kind==="L"&&v.i===6&&v.d===1){expected={reason:"observed_low_six_zero_only",value:0};mask=1;observations++;}
 else if(v.i===17){expected={reason:"even_output_mod_bound",max:18};mask=full(variable);}
 else{expected={reason:"Rules.bounds",max:v.max};mask=full(variable);}
 check(equal(reason,expected),"exact initial observation/bound "+variable);
 const id=records.length;records.push({id,kind:"initial",owner:null,variable,mask,reason});
 initialDomains.push(mask);initialMaps.push(new Map([[mask,id]]));
}
check(observations===19,"only nineteen supplied observations");
const visited=new Set();let reductionCount=0,decisionCount=0,emptyCount=0,splitCount=0;
function visit(nodeID,parentID,parentDomains,parentMaps,ancestors){
 check(nat(nodeID)&&nodeID<203&&!visited.has(nodeID),"unique recorded node");
 const n=c.nodes[nodeID];check(n&&n.id===nodeID&&n.parent===parentID&&n.status==="UNSAT","recorded node identity/status");
 const expectedKeys=["id","parent","decision","reductions","children","trace","status",...(nodeID===0?["domains"]:[]),...(n.empty?["empty"]:["split"])].sort();
 check(equal(Object.keys(n).sort(),expectedKeys),"exact original node field presence/absence");
 visited.add(nodeID);
 const domains=parentDomains.slice(),maps=parentMaps.map(m=>new Map(m));
 const branch=new Set(ancestors);branch.add(nodeID);
 const out={id:nodeID,parent:parentID,decision:null,reductions:[],split:null,empty:null};
 proofNodes[nodeID]=out;
 if(parentID===null)check(nodeID===0&&n.decision===null,"unique initial root");
 else{
  const p=c.nodes[parentID],position=p.children.findIndex(x=>x.node===nodeID);
  check(position>=0&&position<2&&equal(n.decision,{variable:p.split.variable,value:p.split.values[position]}),"ordered saved decision");
  const {variable,value}=n.decision,mask=1<<value,before=domains[variable],parentProof=maps[variable].get(before);
  check(validMask(mask,variable)&&subset(mask,before)&&mask!==before&&parentProof!==undefined,"decision subset and parent proof");
  const id=records.length;records.push({id,kind:"decision",owner:nodeID,variable,value,mask,before,parent_proof:parentProof});
  domains[variable]=mask;maps[variable].set(mask,id);out.decision=id;decisionCount++;
 }
 check(Array.isArray(n.trace)&&n.trace.length===n.reductions,"all saved reductions present");
 for(let traceIndex=0;traceIndex<n.trace.length;traceIndex++){
  const tr=n.trace[traceIndex];check(tr&&nat(tr.constraint)&&tr.constraint<289,"saved constraint reference");
  const co=c.constraints[tr.constraint],slot=co.vars.indexOf(tr.variable);
  check(slot>=0&&co.vars.lastIndexOf(tr.variable)===slot,"recorded target slot identity");
  check(validMask(tr.before,tr.variable)&&validMask(tr.after,tr.variable)&&tr.before===domains[tr.variable]&&tr.before!==0&&tr.after!==tr.before&&subset(tr.after,tr.before),"recorded before/current and strict after subset");
  check(Array.isArray(tr.premises)&&tr.premises.length===co.vars.length,"recorded complete premises");
  const premiseProofs=tr.premises.map((mask,k)=>{
   const variable=co.vars[k];check(validMask(mask,variable)&&mask!==0&&subset(domains[variable],mask),"same-branch premise mask contains current domain");
   const proof=maps[variable].get(mask);check(proof!==undefined,"saved earlier-mask proof is present");
   const rec=records[proof];check(rec.variable===variable&&(rec.mask===mask||rec.after===mask)&&(rec.owner===null||branch.has(rec.owner)),"same-branch immutable premise proof");
   return proof;
  });
  const id=records.length;
  records.push({id,kind:"reduction",owner:nodeID,trace_index:traceIndex,constraint:tr.constraint,variable:tr.variable,slot,before:tr.before,after:tr.after,premises:tr.premises.slice(),premise_proofs:premiseProofs});
  domains[tr.variable]=tr.after;maps[tr.variable].set(tr.after,id);out.reductions.push(id);reductionCount++;
  if(tr.after===0)check(traceIndex===n.trace.length-1,"empty reduction terminates saved trace");
 }
 if(nodeID===0)check(equal(domains,n.domains),"exact recorded root final domain state");
 const zeros=domains.map((m,i)=>m===0?i:-1).filter(i=>i>=0);
 if(n.empty){
  check(zeros.length===1&&Array.isArray(n.children)&&n.children.length===0&&n.split===undefined,"recorded empty leaf");
  const id=out.reductions[out.reductions.length-1],last=records[id];
  check(last&&last.after===0&&n.empty.constraint===last.constraint&&n.empty.variable===last.variable&&zeros[0]===last.variable&&equal(n.empty.before,last.premises),"exact empty-leaf contradiction identity");
  out.empty={constraint:last.constraint,variable:last.variable,proof:id};emptyCount++;
  return;
 }
 check(zeros.length===0&&n.split&&Array.isArray(n.children)&&n.children.length===2,"recorded binary internal node");
 const variable=n.split.variable;check(nat(variable)&&variable<346,"recorded split variable");
 check(equal(n.split.values,vals(domains[variable]))&&n.split.values.length===2,"exhaustive ordered binary cover of current domain");
 const proof=maps[variable].get(domains[variable]);check(proof!==undefined,"split mask proof exists");
 check(n.children.every(x=>x&&x.status==="UNSAT"&&nat(x.node))&&n.children[0].node!==n.children[1].node,"two distinct recorded UNSAT children");
 out.split={variable,values:n.split.values.slice(),proof,children:n.children.map(x=>x.node)};splitCount++;
 for(const child of n.children)visit(child.node,nodeID,domains,maps,branch);
}
visit(0,null,initialDomains,initialMaps,new Set());
check(visited.size===203&&decisionCount===202&&reductionCount===3835&&emptyCount===102&&splitCount===101&&records.length===4383,"complete original binary proof transcription counts");
const needed=new Set();
function mark(id){
 check(nat(id)&&id<records.length,"proof dependency reference");
 if(needed.has(id))return;needed.add(id);const r=records[id];
 if(r.kind==="reduction"){
  const co=c.constraints[r.constraint];
  r.premise_proofs.forEach((p,k)=>{check(p<id,"acyclic proof dependency");if(r.premises[k]!==full(co.vars[k]))mark(p);});
 }else if(r.kind==="decision"){check(r.parent_proof<id,"earlier decision premise");mark(r.parent_proof);}
}
for(const n of proofNodes)mark(n.empty?n.empty.proof:n.split.proof);
const nodeFree=new Array(203),nodeLocal=new Array(203),nodePostorder=[];
const factored=new Set();
function factorNode(id){
 const n=proofNodes[id];check(n&&!factored.has(id),"unique saved node factoring");
 factored.add(id);
 const localIDs=n.reductions.filter(recID=>needed.has(recID)),local=new Set(localIDs),used=new Set();
 for(const recID of localIDs){
  const rec=records[recID],co=c.constraints[rec.constraint];
  check(rec.owner===id&&rec.kind==="reduction","node emits only its own retained reductions");
  rec.premise_proofs.forEach((p,k)=>{if(rec.premises[k]!==full(co.vars[k]))used.add(p);});
 }
 if(n.empty)used.add(n.empty.proof);
 else{
  used.add(n.split.proof);
  for(const childID of n.split.children){
   factorNode(childID);
   const child=proofNodes[childID];
   for(const p of nodeFree[childID])if(p!==child.decision)used.add(p);
  }
 }
 const free=[...used].filter(p=>!local.has(p)).sort((a,b)=>a-b),ancestors=new Set();
 for(let parent=n.parent;parent!==null;parent=proofNodes[parent].parent)ancestors.add(parent);
 for(const p of free){
  const rec=records[p];check(rec&&needed.has(p),"needed free record proof");
  check(rec.owner===null||ancestors.has(rec.owner)||(rec.owner===id&&rec.kind==="decision"&&p===n.decision),"free proof comes from initial facts, ancestors, or this node's decision");
  check(!local.has(p),"local reduction is not a parameter");
 }
 const available=new Set(free);
 for(const recID of localIDs){
  const rec=records[recID],co=c.constraints[rec.constraint];
  rec.premise_proofs.forEach((p,k)=>{if(rec.premises[k]!==full(co.vars[k]))check(available.has(p),"node-local proof order supplies every non-full premise");});
  available.add(recID);
 }
 if(n.empty)check(available.has(n.empty.proof),"node-local contradiction is available");
 else{
  check(available.has(n.split.proof),"node-local exhaustive split proof is available");
  for(const childID of n.split.children){
   const child=proofNodes[childID];
   for(const p of nodeFree[childID])check(p===child.decision||available.has(p),"child free parameter is parent-local, parent-free, or its own branch decision");
  }
 }
 nodeFree[id]=free;nodeLocal[id]=localIDs;nodePostorder.push(id);
}
factorNode(0);
check(factored.size===203&&nodePostorder.length===203&&new Set(nodePostorder).size===203,"all203 original nodes factored exactly once");
check(nodePostorder[nodePostorder.length-1]===0,"root is last in postorder");
check(nodeFree[0].every(id=>records[id].kind==="initial"&&records[id].owner===null),"root free proofs are only original initial facts");
const postorderIndex=new Map(nodePostorder.map((id,k)=>[id,k]));
for(const n of proofNodes)if(n.split)for(const child of n.split.children)check(postorderIndex.get(child)<postorderIndex.get(n.id),"every called child lemma precedes its parent");
const list=m=>"(["+vals(m).join(",")+"] : List Nat)";
const dom=(m,e)=>m===0?"False":e+" ∈ "+list(m);
function form(type,names){
 if(type==="low"||type==="high")return "(("+names[0]+"+"+names[1]+")/10)";
 if(type==="even")return "(("+names[0]+"+"+names[1]+")%10+("+names[2]+"+"+names[3]+")%10)";
 if(type==="odd")return "(("+names[0]+"+"+names[1]+")%10+("+names[0]+"+"+names[2]+")%10)";
 fail("unknown scalar law");
}
function caps(type){
 if(type==="low"||type==="high")return [19,2];
 if(type==="even")return [19,2,19,2];
 if(type==="odd")return [19,2,2];
 fail("unknown finite law");
}
function specFull(spec,slot){return (1<<((slot===caps(spec.type).length)?((spec.type==="low"||spec.type==="high")?2:19):caps(spec.type)[slot]))-1;}
const specKey=spec=>JSON.stringify([spec.type,spec.slot,spec.premises,spec.after]);
function proposition(spec){
 const cs=caps(spec.type),names=cs.map((_,i)=>"x"+i),expressions=[...names.map(n=>n+".val"),form(spec.type,names.map(n=>n+".val"))];
 check(nat(spec.slot)&&spec.slot<expressions.length&&Array.isArray(spec.premises)&&spec.premises.length===expressions.length,"finite specification arity");
 for(let k=0;k<expressions.length;k++)check(nat(spec.premises[k])&&spec.premises[k]>0&&subset(spec.premises[k],specFull(spec,k)),"finite premise mask");
 check(nat(spec.after)&&subset(spec.after,specFull(spec,spec.slot)),"finite conclusion mask");
 const binders=names.map((n,i)=>"("+n+" : Fin "+cs[i]+")").join(" ");
 const hypotheses=spec.premises.map((m,i)=>m===specFull(spec,i)?null:dom(m,expressions[i])).filter(Boolean);
 return "∀ "+binders+",\n    "+[...hypotheses,dom(spec.after,expressions[spec.slot])].join(" →\n    ");
}
check(prior&&prior.schema==="p196-query18-column18-lean-generation-v1"&&prior.status==="SOURCE_ONLY_KERNEL_CHECKS_NOT_EXECUTED"&&prior.rules_sha256===INPUTS.foundation.sha256&&Array.isArray(prior.lemma_specs)&&prior.lemma_specs.length===502&&Array.isArray(prior.sources)&&prior.sources.length===9&&typeof prior.reference_source==="string","exact historical generation catalogue");
const first=prior.reference_source.indexOf("private theorem step_"),mainStart=prior.reference_source.indexOf("theorem stencil_excluded_with_highs");
check(first>=0&&mainStart>first,"historical private declaration boundaries");
const region=prior.reference_source.slice(first,mainStart),blocks=region.match(/private theorem step_[\s\S]*?(?=private theorem step_|$)/g);
check(blocks&&blocks.length===502&&blocks.join("")===region,"all original private finite declarations");
const oldCatalogue=new Map();
for(let part=0;part<8;part++){
 const old=prior.sources[part],b=ACCEPTED_BINDINGS[part+1],start=part*64,end=Math.min(start+64,502);
 check(old.module===b.module&&equal(old.range,[start,end])&&equal(old.endpoints,expectedEndpoints(b)),"original support module partition");
 textMatches(old.source,b.source,"original support source "+part);textMatches(old.audit,b.audit,"original support audit "+part);
}
for(let k=0;k<502;k++){
 const spec=prior.lemma_specs[k],name="step_"+String(k).padStart(3,"0"),part=Math.floor(k/64);
 check(spec.name===name,"original finite declaration name");
 const prop=proposition(spec),header="private theorem "+name+" : "+prop+" := by\n";
 check(blocks[k].startsWith(header),"exact rendered proposition matches original private declaration "+name);
 const publicBlock=blocks[k].replace("private theorem ","theorem ");
 check(prior.sources[part].source.includes(publicBlock)&&prior.sources[part].source.indexOf(publicBlock)===prior.sources[part].source.lastIndexOf(publicBlock),"exact original public declaration "+name);
 const key=specKey(spec);check(!oldCatalogue.has(key),"unique original finite proposition key");
 oldCatalogue.set(key,{name,part,module:prior.sources[part].module,proposition:prop});
}
const freshCatalogue=new Map(),freshSpecs=[],lemmaFor={},reused=new Map();
for(const rec of records){
 if(rec.kind!=="reduction"||!needed.has(rec.id))continue;
 const co=c.constraints[rec.constraint],spec={type:co.type,slot:rec.slot,premises:rec.premises.slice(),after:rec.after},key=specKey(spec),prop=proposition(spec),old=oldCatalogue.get(key);
 if(old){
  check(old.proposition===prop,"matching catalogue key has exact original proposition");
  lemmaFor[rec.id]={name:"Certificate."+old.name,module:old.module,reused:true};
  if(!reused.has(key))reused.set(key,{key,name:old.name,module:old.module,proposition:prop,records:[]});
  reused.get(key).records.push(rec.id);
 }else{
  let fresh=freshCatalogue.get(key);
  if(!fresh){fresh={...spec,name:"step_"+String(freshSpecs.length).padStart(3,"0"),proposition:prop,records:[]};freshSpecs.push(fresh);freshCatalogue.set(key,fresh);}
  check(fresh.proposition===prop,"deduplicated new proposition");
  fresh.records.push(rec.id);
  lemmaFor[rec.id]={name:"LowSixZeroCertificate."+fresh.name,module:PREFIX+"ThirteenSixEighteenLowSixZeroSupport.Part"+String(Math.floor(freshSpecs.indexOf(fresh)/64)).padStart(3,"0"),reused:false};
 }
}
const opts="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 8000000\n\n";
function finiteProof(spec){
 const cs=caps(spec.type),names=cs.map((_,i)=>"x"+i);
 if(spec.after!==0)return "  decide +kernel\n";
 const hs=spec.premises.map((mask,index)=>({mask,index,name:"h"+index})).filter(h=>h.mask!==specFull(spec,h.index));
 check(hs.length>0&&hs.every(h=>h.mask!==0),"nonempty bounded contradiction hypotheses");
 let proof="  intro "+[...names,...hs.map(h=>h.name)].join(" ")+"\n";
 for(let i=0;i<cs.length;i++)if(spec.premises[i]===specFull(spec,i))proof+="  have bound"+i+" : "+names[i]+".val < "+cs[i]+" := "+names[i]+".isLt\n";
 proof+="  simp only [List.mem_cons, List.not_mem_nil, or_false] at "+hs.map(h=>h.name).join(" ")+"\n";
 const splits=hs.filter(h=>vals(h.mask).length>1).map(h=>"rcases "+h.name+" with "+vals(h.mask).map(()=>h.name).join(" | "));
 return proof+"  "+[...splits,"omega"].join(" <;> ")+"\n";
}
const freshBlocks=freshSpecs.map(s=>"theorem "+s.name+" : "+s.proposition+" := by\n"+finiteProof(s)+"\n");
const sources=[];
for(let start=0;start<freshSpecs.length;start+=64){
 const end=Math.min(start+64,freshSpecs.length),part=String(sources.length).padStart(3,"0"),module=PREFIX+"ThirteenSixEighteenLowSixZeroSupport.Part"+part,names=freshSpecs.slice(start,end).map(s=>s.name);
 const endpoints=names.map(n=>NS+".LowSixZeroCertificate."+n);
 const source="import "+PREFIX+"ThirteenSixEighteenRules\n\nnamespace "+NS+".LowSixZeroCertificate\n"+opts+freshBlocks.slice(start,end).join("")+names.map(n=>"#print axioms "+n+"\n").join("")+"end "+NS+".LowSixZeroCertificate\n";
 const audit="import "+module+"\n"+endpoints.map(n=>"#print axioms "+n+"\n").join("");
 sources.push({module,source,audit,endpoints,range:[start,end],role:"new_recorded_finite_implications_only",status:"SOURCE_ONLY_NATIVE_PENDING"});
}
const reusedModules=[...new Set([...reused.values()].map(x=>x.module))].sort();
const finiteModules=sources.map(s=>s.module),nodeModules=[];
const nodeNamespace=NS+".LowSixZeroNodes";
const nodeName=id=>"node_"+String(id).padStart(3,"0");
function term(variable){const v=c.vars[variable];return v.kind+" "+v.i+" "+v.d;}
function recordMask(rec){return rec.kind==="reduction"?rec.after:rec.mask;}
function bound(variable){
 const v=c.vars[variable];check(v.i<=16,"no terminal source-bound use");
 const projection=v.kind==="A"?".1":v.kind==="L"?".2.1":".2.2";
 return "((r.bounds "+v.i+" (by decide) "+v.d+")"+projection+")";
}
function finite(variable){check(c.vars[variable].i<=16,"finite law inputs are source rows");return "⟨"+term(variable)+",Nat.lt_succ_of_le "+bound(variable)+"⟩";}
function equation(co){
 const terms=co.vars.map(v=>"("+term(v)+")"),last=terms.length-1;
 return term(co.vars[last])+" = "+form(co.type,terms.slice(0,last));
}
function emitReduction(emit,recID,indent){
 const rec=records[recID],co=c.constraints[rec.constraint],last=co.vars.length-1;
 emit(indent,"have h"+rec.id+" : "+dom(rec.after,term(rec.variable))+" := by");
 const parity=co.type==="even"||co.type==="odd"?" (by decide)":"";
 emit(indent+2,"have he : "+equation(co)+" := r."+co.type+" "+co.i+" (by decide)"+parity+" "+co.d+" (by decide) (by decide)");
 let call=NS+"."+lemmaFor[rec.id].name+" "+co.vars.slice(0,last).map(finite).join(" ");
 for(let k=0;k<co.vars.length;k++){
  if(rec.premises[k]===full(co.vars[k]))continue;
  check(needed.has(rec.premise_proofs[k]),"retained prerequisite proof");
  call+=" "+(k===last?"(by simpa only [he] using h"+rec.premise_proofs[k]+")":"h"+rec.premise_proofs[k]);
 }
 emit(indent+2,"have hs := "+call);
 emit(indent+2,rec.slot===last&&rec.after!==0?"simpa only [he] using hs":"exact hs");
}
function nodeDeclaration(id){
 const n=proofNodes[id],free=nodeFree[id];
 let out="theorem "+nodeName(id)+" (A L H : Nat → Nat → Nat)\n    (r : Rules A L H)";
 for(const p of free){const rec=records[p];out+="\n    (h"+p+" : "+dom(recordMask(rec),term(rec.variable))+")";}
 out+=" : False := by\n";
 const emit=(indent,line)=>{out+=" ".repeat(indent)+line+"\n";};
 for(const recID of nodeLocal[id])emitReduction(emit,recID,2);
 if(n.empty)emit(2,"exact h"+n.empty.proof);
 else{
  const variable=n.split.variable,[a,b]=n.split.values;
  emit(2,"have cases"+id+" : "+term(variable)+"="+a+" ∨ "+term(variable)+"="+b+" := by");
  emit(4,"simpa only [List.mem_cons,List.not_mem_nil,or_false] using h"+n.split.proof);
  const branchNames=n.split.children.map((childID,j)=>(nodeFree[childID].includes(proofNodes[childID].decision)?"hc":"_hc")+id+"_"+j);
  emit(2,"rcases cases"+id+" with "+branchNames.join(" | "));
  for(let j=0;j<2;j++){
   emit(2,"·");
   const child=proofNodes[n.split.children[j]],decision=records[child.decision];
   check(decision.variable===variable&&decision.value===n.split.values[j],"exact emitted saved branch");
   if(nodeFree[child.id].includes(decision.id))emit(4,"have h"+decision.id+" : "+dom(decision.mask,term(variable))+" := by simpa using "+branchNames[j]);
   emit(4,"exact "+nodeNamespace+"."+nodeName(child.id)+" A L H r"+nodeFree[child.id].map(p=>" h"+p).join(""));
  }
 }
 return out+"\n";
}
for(let start=0;start<nodePostorder.length;start+=16){
 const end=Math.min(start+16,nodePostorder.length),part=String(nodeModules.length).padStart(3,"0");
 const nodeModule=PREFIX+"ThirteenSixEighteenLowSixZeroNodes.Part"+part,ids=nodePostorder.slice(start,end);
 const imports=start===0?[PREFIX+"ThirteenSixEighteenRules",...reusedModules,...finiteModules]:[nodeModules[nodeModules.length-1]];
 const names=ids.map(nodeName),endpoints=names.map(n=>nodeNamespace+"."+n);
 const nodeSource=imports.map(m=>"import "+m+"\n").join("")+"\nnamespace "+nodeNamespace+"\n"+opts+ids.map(nodeDeclaration).join("")+names.map(n=>"#print axioms "+n+"\n").join("")+"end "+nodeNamespace+"\n";
 const nodeAudit="import "+nodeModule+"\n"+endpoints.map(n=>"#print axioms "+n+"\n").join("");
 sources.push({module:nodeModule,source:nodeSource,audit:nodeAudit,endpoints,node_ids:ids,postorder_range:[start,end],role:"factored_original_saved_nodes_only",status:"SOURCE_ONLY_NATIVE_PENDING"});
 nodeModules.push(nodeModule);
}
check(nodeModules.length===13,"203 original node lemmas partition into thirteen modules of at most sixteen");
const module=PREFIX+"ThirteenSixEighteenLowSixZero";
let source="import "+nodeModules[nodeModules.length-1]+"\n\n/-! Root composition of the original203-node saved proof tree. Every node is\nan individually audited lemma with exactly its free record-proof parameters.\nOnly original initial facts are supplied here. Matching finite implications\nreuse accepted support objects; no solver, propagation, new branching,\nhidden periodicity or physical realization is assumed. -/\nnamespace "+NS+"\n"+opts+
"theorem stencil_excluded_low_six_zero (A L H : Nat → Nat → Nat)\n    (r : Rules A L H) (values : Values A) (lowSix : L 6 1=0) : False := by\n";
const emit=(indent,line)=>{source+=" ".repeat(indent)+line+"\n";};
for(const recID of nodeFree[0]){
 const rec=records[recID],v=c.vars[rec.variable];check(rec.kind==="initial","main builds only initial free facts");
 emit(2,"have h"+rec.id+" : "+dom(rec.mask,term(rec.variable))+" := by");
 if(rec.reason.reason==="Values")emit(4,"simpa [word] using (values ⟨"+v.i+",by decide⟩)");
 else if(rec.reason.reason==="observed_low_six_zero_only")emit(4,"simpa using lowSix");
 else if(rec.reason.reason==="even_output_mod_bound"){
  check(v.kind==="A"&&v.i===17,"terminal coefficient bound only");
  const co=c.constraints.find(x=>x.type==="even"&&x.i===16&&x.d===v.d);check(co,"final even update exists");
  emit(4,"have he : "+equation(co)+" := r.even 16 (by decide) (by decide) "+v.d+" (by decide) (by decide)");
  emit(4,"have hm0 : (A 16 "+v.d+"+L 16 "+v.d+")%10<10 := Nat.mod_lt _ (by decide)");
  emit(4,"have hm1 : (A 16 "+(v.d+1)+"+H 16 "+v.d+")%10<10 := Nat.mod_lt _ (by decide)");
  emit(4,"have hb : A 17 "+v.d+"≤18 := by omega");
  emit(4,"change A 17 "+v.d+" ∈ List.range 19");
  emit(4,"exact List.mem_range.mpr (Nat.lt_succ_of_le hb)");
 }else{
  emit(4,"change "+term(rec.variable)+" ∈ List.range "+(v.max+1));
  emit(4,"exact List.mem_range.mpr (Nat.lt_succ_of_le "+bound(rec.variable)+")");
 }
}
emit(2,"exact "+nodeNamespace+"."+nodeName(0)+" A L H r"+nodeFree[0].map(p=>" h"+p).join(""));
source+="\ntheorem inlet_six_forced_one (A L H : Nat → Nat → Nat)\n    (r : Rules A L H) (values : Values A) : L 6 1=1 := by\n  have hb : L 6 1≤1 := (r.bounds 6 (by decide) 1).2.1\n  have hz : L 6 1≠0 := by\n    intro hzero\n    exact stencil_excluded_low_six_zero A L H r values hzero\n  omega\n\n"+
"open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift\nopen N228Construction N76UniformTwoCap N76PhysicalBridge\nopen SpatialFourRigidity.PeriodFree\nopen FiniteNormalizedFieldReadouts\n\n"+
"theorem fields_excluded_low_six_zero {M T : Nat}\n    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)\n    (ht : t+17≤T) (hc : c+2<M) (heven : t%2=0)\n    (ho : ∀ u, t≤u → u≤t+17 → origin u+7≤c)\n    (values : Values (fun i d => Fields.column E (t+i) (c-d)))\n    (lowSix : Fields.inlet E (t+6) (c-1)=0) : False :=\n  stencil_excluded_low_six_zero _ _ _\n    (EvenFourSixEighteenTurn.fields_rules E h t c ht hc heven ho)\n    values lowSix\n\n"+
"theorem fields_normalized_excluded_low_six_zero {M T : Nat}\n    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)\n    (ht : t+17≤T) (hc : c+2<M) (heven : t%2=0)\n    (ho : ∀ u, t≤u → u≤t+17 → origin u+7≤c)\n    (values : Values (fun i d =>\n      normalizeCoefficient rotation (Fields.column E (t+i) (c-d))))\n    (lowSix : normalizeInlet rotation (Fields.inlet E (t+6) (c-1))=0) : False :=\n  stencil_excluded_low_six_zero _ _ _\n    (EvenFourSixEighteenTurn.fields_normalized_rules E h rotation t c\n      ht hc heven ho) values lowSix\n\n";
const names=["stencil_excluded_low_six_zero","inlet_six_forced_one","fields_excluded_low_six_zero","fields_normalized_excluded_low_six_zero"];
const endpoints=names.map(n=>NS+"."+n),audit="import "+module+"\n"+endpoints.map(n=>"#print axioms "+n+"\n").join("");
source+=names.map(n=>"#print axioms "+n+"\n").join("")+"end "+NS+"\n";
sources.push({module,source,audit,endpoints,role:"factored_saved_tree_single_inlet_exclusion_and_same_fields",status:"SOURCE_ONLY_NATIVE_PENDING"});
for(const s of sources){
 check(!/\bsorry\b|\badmit\b|^\s*axiom\s/m.test(s.source),"no proof placeholders");
 s.source_identity=hashText(s.source);s.audit_identity=hashText(s.audit);
}
check(sources.length===finiteModules.length+14,"fresh finite parts plus thirteen node parts and one main");
const nativeCohorts=[];
for(let start=0;start<sources.length;start+=32){
 const rows=sources.slice(start,start+32);
 nativeCohorts.push({index:nativeCohorts.length,modules:rows.map(s=>s.module),target_count:rows.length,audit_count:rows.reduce((n,s)=>n+s.endpoints.length,0),requires_actual_acceptance_of_previous_cohorts:nativeCohorts.length>0,status:"SOURCE_ONLY_NATIVE_NOT_PREPARED"});
}
check(nativeCohorts.every(x=>x.target_count<=32),"existing native publication cap is never increased");
return {
 schema:"p196-query18-column-low6-zero-lean-generation-v1",
 status:"SOURCE_ONLY_KERNEL_CHECKS_NOT_EXECUTED",
 inputs:INPUTS,accepted_prerequisites:accepted,
 source_module:module,source_modules:sources.map(s=>s.module),sources,
 records,proof_nodes:proofNodes,
 node_free_records:nodeFree,node_local_reductions:nodeLocal,node_postorder:nodePostorder,
 root_free_records:nodeFree[0],node_modules:nodeModules,native_cohorts:nativeCohorts,
 needed_records:[...needed].sort((a,b)=>a-b),
 reused_finite_lemmas:[...reused.values()],
 fresh_finite_lemma_specs:freshSpecs,lemma_for_record:lemmaFor,
 counts:{original_variables:346,original_laws:289,original_observations:19,recorded_nodes:203,recorded_decisions:202,recorded_reductions:3835,recorded_empty_leaves:102,recorded_binary_splits:101,transcribed_records:4383,retained_initial:nodeFree[0].length,retained_reductions:records.filter(r=>r.kind==="reduction"&&needed.has(r.id)).length,reused_unique_finite_lemmas:reused.size,fresh_unique_finite_lemmas:freshSpecs.length,new_finite_support_modules:finiteModules.length,factored_node_lemmas:203,factored_node_modules:nodeModules.length,node_lemma_partition_cap:16,new_support_modules:finiteModules.length+nodeModules.length,source_modules:sources.length,audited_new_endpoints:freshSpecs.length+207,accepted_support_modules:8,accepted_prerequisite_endpoints:503,finite_lemma_partition_cap:64,native_cohort_target_cap:32,native_cohorts:nativeCohorts.length},
 original_records_preserved:true,earlier_same_branch_masks_retained:true,
 tuple_evaluations:0,propagation_calls:0,new_branch_decisions:0,solver_calls:0,
 graph_calls:0,query_calls:0,compiler_calls:0,checker_calls:0,
 accepted_proofs_repeated:0,object_decodes:0,lean_verified:false,
 hidden_period_assumed:false,physical_realization_claimed:false,
 physical_scope:"Same actual Fields, fixed rotation, t+17 horizon, origin+7 margin; only the coefficient word and source inlet L6,1=0 are observed. Terminal inlet/high ports remain free."
};
}
