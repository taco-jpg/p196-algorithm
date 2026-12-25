function formatOriginalSavedSixSources(rawSix,rawD,rawCoverage,rawNegatives,hashUtf8){
"use strict";
const frozen=[
["six",rawSix,"ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42",1412837],
["D",rawD,"90c4dd20b227f030fbe52abca8f453342c6067767d92c22986fac9da2982ca0b",733133],
["coverage",rawCoverage,"7643224ffd6c7791f2b493b56dd0eb5649aedab19e748826bf1845563aee2d6c",6460],
["negatives",rawNegatives,"fb01daa3bb555417999802a40170ab5880939a2ca7dfc0d569b4bf2cd2e11773",8501]
];
function need(c,m){if(!c)throw Error(m);}
for(const [name,raw,sha,bytes] of frozen){const h=hashUtf8(raw);need(h.sha256===sha&&h.bytes===bytes,"Exact input "+name);}
const original=JSON.parse(rawSix),nodes=original.graph.five_row_nodes,adj=original.graph.adjacency,old=original.graph.old_history_codes,cuts=original.rejected_six_row_arrows;
need(nodes.length===2911&&adj.length===2911&&old.length===2314,"Original index dimensions");
need(cuts.length===11,"Exactly11 original rejected pairs");
const isNat=(v,n)=>Number.isSafeInteger(v)&&v>=0&&v<n;
const buckets=Array.from({length:2314},()=>[]);
for(let q=0;q<nodes.length;q++){
 const n=nodes[q];
 need(isNat(n.old_source_history_id,2314)&&isNat(n.old_target_history_id,2314),"Original history bound");
 need(Array.isArray(n.path)&&n.path.length===5&&n.path.every(x=>isNat(x,159)),"Original five labels");
 buckets[n.old_source_history_id].push(q);
 need(Array.isArray(adj[q])&&adj[q].every(x=>isNat(x,2911)),"Original outgoing IDs");
 need(new Set(adj[q]).size===adj[q].length,"Original duplicate outgoing ID");
}
const edgeCount=adj.reduce((n,row)=>n+row.length,0);
need(edgeCount===5453,"Exact original edge count");
need(nodes.reduce((n,row)=>n+buckets[row.old_target_history_id].length,0)===5464,"Exact composable candidate count");
const cases=[],caseKeys=new Map(),rejectBySource=new Map(),originalPairs=[];
for(const cut of cuts){
 const s=cut.source_five_id,t=cut.target_five_id;
 need(isNat(s,2911)&&isNat(t,2911)&&cut.violations.length===1,"Exact rejected pair shape");
 need(!adj[s].includes(t),"Rejected pair already retained");
 need(nodes[t].old_source_history_id===nodes[s].old_target_history_id,"Rejected pair composability");
 const v=cut.violations[0],p=v.parameters;
 need(v.column==="w"&&p.length===16,"Original W-only rejection");
 need(p.every((x,i)=>isNat(x,i<6?19:2)),"Original16-parameter bounds");
 const key=JSON.stringify(p);let c=caseKeys.get(key);
 if(c===undefined){c=cases.length;caseKeys.set(key,c);cases.push(p.slice());}
 if(!rejectBySource.has(s))rejectBySource.set(s,[]);
 rejectBySource.get(s).push([t,c]);originalPairs.push({source:s,target:t,column:0,negative:c,parameters:p.slice()});
}
need(cases.length===7,"Exactly7 unique negative tuples");
for(let i=0;i<7;i++)need(rawNegatives.includes("theorem not_supported_"+String(i).padStart(2,"0")+" :\n    ¬ Supported "+cases[i].join(" ")+" := by"),"Exact negative theorem type");
const opts="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 20000\nset_option maxHeartbeats 8000000\n";
const root="UniformSixRelaxationProbe",prefix="P196."+root;
function binary(rows,render,fallback){
 if(rows.length===0)return fallback;
 if(rows.length===1)return "(if n="+rows[0][0]+" then "+render(rows[0][1])+" else "+fallback+")";
 const m=Math.floor(rows.length/2);
 return "(if n<"+rows[m][0]+" then "+binary(rows.slice(0,m),render,fallback)+" else "+binary(rows.slice(m),render,fallback)+")";
}
function chunked(name,type,rows,render,fallback){
 let out="",chunks=[];
 for(let lo=0;lo<rows.length;lo+=64){
  const part=rows.slice(lo,lo+64),cn=name+"Chunk"+String(chunks.length).padStart(3,"0");
  chunks.push([part[0][0],cn]);
  out+="private def "+cn+" (n : Nat) : "+type+" :=\n  "+binary(part,render,fallback)+"\n\n";
 }
 function dispatch(cs){if(cs.length===1)return cs[0][1]+" n";const m=Math.floor(cs.length/2);return "(if n<"+cs[m][0]+" then "+dispatch(cs.slice(0,m))+" else "+dispatch(cs.slice(m))+")";}
 out+="def "+name+" (n : Nat) : "+type+" :=\n  "+(chunks.length?dispatch(chunks):fallback)+"\n\n";
 return out;
}
const list=a=>"["+a.join(",")+"]",pairList=a=>"["+a.map(p=>"("+p[0]+","+p[1]+")").join(",")+"]";
const dataModule=prefix+".SavedSixSuccessorTables",dataNamespace=root+".SavedSixSuccessorTables";
let data="import "+prefix+".SavedSixSuccessorCoverage\nimport "+prefix+".SavedFourHistoryTables\n\n";
data+="/-! Literal original saved-six tables. All2911 seed IDs and5453 outgoing arrows retain their original order. bySource is only an index of original seed-source IDs. Seven negative tuples cover the eleven original cuts; no support or graph search is performed. Raw bounded IDs use the accepted shared seed constructor. This data module asserts no completeness. -/\nnamespace "+dataNamespace+"\nopen SavedFiveHistorySeedCoverage SavedSixSuccessorCoverage\n"+opts+"\n";
data+=chunked("outgoingRaw","List Nat",adj.map((v,i)=>[i,v]),list,"[]");
data+=chunked("bySourceRaw","List Nat",buckets.map((v,i)=>[i,v]),list,"[]");
data+=chunked("rejectedRaw","List (Nat × Nat)",[...rejectBySource.entries()].sort((a,b)=>a[0]-b[0]),pairList,"[]");
data+="def negativeOfNat (n : Nat) : NegativeId := ⟨n%7,Nat.mod_lt n (by decide)⟩\n\n";
data+="def rejectionOfRaw (r : Nat × Nat) : Rejection :=\n  ⟨SavedFourHistoryTables.seedOfNat r.1,⟨0,by decide⟩,negativeOfNat r.2⟩\n\n";
data+="def casePorts (i : NegativeId) : SixPorts :=\n  match i.val with\n";
for(let i=0;i<6;i++)data+="  | "+i+" => ⟨"+cases[i].join(",")+"⟩\n";
data+="  | _ => ⟨"+cases[6].join(",")+"⟩\n\n";
data+="def S : SixTables where\n  outgoing := fun q => (outgoingRaw q.val).map SavedFourHistoryTables.seedOfNat\n  bySource := fun u => (bySourceRaw u.val).map SavedFourHistoryTables.seedOfNat\n  rejected := fun q => (rejectedRaw q.val).map rejectionOfRaw\n  cases := casePorts\n\n#print axioms S\nend "+dataNamespace+"\n";
const sources=[];
function add(module,text,endpoints,extra={}){
 const sourcePath="sources/"+module.replaceAll(".","/")+".lean";
 const audit="import "+module+"\n"+endpoints.map(x=>"#print axioms "+x).join("\n")+"\n";
 sources.push({module,source_path:sourcePath,source:text,source_identity:hashUtf8(text),endpoints,audit_path:"audits/"+module.replaceAll(".","_")+".lean",audit,audit_identity:hashUtf8(audit),...extra});
}
add(dataModule,data,[dataNamespace+".S"],{kind:"literal-data",original_outgoing_rows:2911,original_source_index_rows:2314});
const ns=root+".SavedSixSuccessorCertificate",blockModules=[],startNames=[],successorNames=[];
for(let first=0;first<182;first+=4){
 const ci=Math.floor(first/4),local="Block"+String(ci).padStart(2,"0"),module=prefix+".SavedSixSuccessorCertificate."+local;
 blockModules.push(module);
 let text="import "+dataModule+"\n\nnamespace "+ns+"."+local+"\nopen SavedFiveHistorySeedCoverage SavedSixSuccessorCoverage SavedFourHistoryTables SavedSixSuccessorTables\n"+opts+"\n",endpoints=[];
 for(let b=first;b<Math.min(first+4,182);b++){
  const digits=String(b).padStart(3,"0"),sn="start_"+digits,en="successor_"+digits;
  text+="theorem "+sn+" : Block16 (StartRow D S) "+b+" := by decide\n\n";
  text+="theorem "+en+" : Block16 (SuccessorRow D S) "+b+" := by decide\n\n";
  endpoints.push(ns+"."+local+"."+sn,ns+"."+local+"."+en);
  startNames.push(local+"."+sn);successorNames.push(local+"."+en);
 }
 for(const ep of endpoints)text+="#print axioms "+ep+"\n";
 text+="end "+ns+"."+local+"\n";
 add(module,text,endpoints,{kind:"finite-row-proof",block_first:first,block_last:Math.min(first+3,181),new_decide_obligations:endpoints.length});
}
function finCases(names){let out="(fun j => Fin.elim0 j)";for(let i=names.length-1;i>=0;i--)out="(Fin.cases ("+names[i]+") "+out+")";return out;}
const assemblyModule=prefix+".SavedSixSuccessorCertificate";
let assembly=blockModules.map(x=>"import "+x).join("\n")+"\nimport "+prefix+".OriginalSavedSixNegativeSupport\n\nnamespace "+ns+"\nopen SavedFiveHistorySeedCoverage SavedSixSuccessorCoverage SavedFourHistoryTables SavedSixSuccessorTables\n"+opts+"\n";
assembly+="theorem start_blocks : ∀ b : Fin 182, Block16 (StartRow D S) b.val := by\n  exact "+finCases(startNames)+"\n\n";
assembly+="theorem successor_blocks : ∀ b : Fin 182, Block16 (SuccessorRow D S) b.val := by\n  exact "+finCases(successorNames)+"\n\n";
assembly+="theorem negatives : ∀ i : NegativeId, NegativeRow S i := by\n  exact "+finCases(cases.map((_,i)=>"OriginalSavedSixNegativeSupport.not_supported_"+String(i).padStart(2,"0")))+"\n\n";
assembly+="theorem certificate : Certificate D S :=\n  certificate_of_blocks D S start_blocks successor_blocks negatives\n\n";
const finalEndpoints=["start_blocks","successor_blocks","negatives","certificate"].map(x=>ns+"."+x);
for(const ep of finalEndpoints)assembly+="#print axioms "+ep+"\n";
assembly+="end "+ns+"\n";
add(assemblyModule,assembly,finalEndpoints,{kind:"assembly-only",dependencies_pending:true});
need(sources.length===48&&startNames.length===182&&successorNames.length===182,"Exact source and row-proof counts");
need(sources.reduce((n,x)=>n+x.endpoints.length,0)===369,"Exact audit count");
const sourceBytes=sources.reduce((n,x)=>n+x.source_identity.bytes,0);
need(sourceBytes<=2097152,"2MiB source cap");
for(const s of sources)need(!/\b(sorry|admit|unsafe|native_decide)\b/.test(s.source),"Forbidden proof shortcut");
return{schema:"p196-original-saved-six-literal-certificate-source-result-v1",status:"SOURCES_FORMATTED_ONLY_NATIVE_PENDING",source_inputs:frozen.map(([role,,sha256,bytes])=>({role,sha256,bytes})),counts:{seed_ids:2911,history_ids:2314,outgoing_arrows:5453,composable_pairs:5464,rejected_pairs:11,negative_tuples:7,start_blocks:182,successor_blocks:182,block_modules:46,sources:48,endpoint_audits:369,source_bytes:sourceBytes},original_pairs:originalPairs,negative_tuples:cases,sources,semantic_checks:{all_original_ids_retained:true,all_original_adjacency_lists_order_preserved:true,source_index_is_original_id_buckets:true,only_original_rejections_used:true,negative_types_exact:true,no_history_injectivity_assumed:true,no_support_decider_in_row_predicates:true,negative_proofs_separate:true,raw_D_unchanged:true},execution:{formatter_invocations:1,old_formatter_invocations:0,graph_queries:0,SCC_calls:0,support_solver_calls:0,compiler_calls:0,checker_calls:0},lean_verified:false,physical_entry_claimed:false,P196_decided:false};
}
