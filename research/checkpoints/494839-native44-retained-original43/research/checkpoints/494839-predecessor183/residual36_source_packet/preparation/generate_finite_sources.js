function generateResidual36Finite(saved,input) {
 "use strict";
 if(saved.status!=="COMPLETE" || saved.scope.source_phase!==27 ||
   saved.scope.terminal_phase!==36 || input.roots.length!==6)
   throw Error("saved continuation scope");
 const ns="W20ScalarT240.Terminal22Selected16ResidualThrough36";
 const pre="Terminal22Selected16ResidualThrough36",files={},partitions=[];
 const j=x=>JSON.stringify(x);
 const compare=(a,b)=>{for(let k=0;k<Math.min(a.length,b.length);k++)if(a[k]!==b[k])return a[k]-b[k];return a.length-b.length;};
 const sorted=rows=>rows.slice().sort(compare);
 const tree=rows=>{
   if(!rows.length)return "(.empty)";
   const m=Math.floor(rows.length/2);
   return "(.node "+tree(rows.slice(0,m))+" "+j(rows[m])+" "+tree(rows.slice(m+1))+")";
 };
 const per=(s,r)=>sorted(saved.nodes.filter(n=>n.phase===s &&
   n.context_ids.some(c=>input.context_table[c].root===r)).map(n=>n.prefix));
 const head=imports=>imports.map(x=>"import P196.W20ScalarT240."+x).join("\n")+
   "\n\nnamespace "+ns+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest\n"+
   "open Terminal22Preimage171Earlier\n"+
   "set_option autoImplicit false\nset_option Elab.async false\n"+
   "set_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n";
 const fin=i=>"(⟨"+i+", by decide⟩ : Fin 6)";
 const previous="Terminal22Selected16ResidualThrough27";
 let literals=head([pre+"Guards",previous+"Finite"]);
 literals+="def seedRows : List (List Nat) := "+j(input.roots.map(r=>r.prefix))+"\n\n"+
   "def seed (i : Fin 6) : List Nat := seedRows.getD i.val []\n\n";
 for(let s=27;s<=36;s++){
   literals+="def pTree"+s+" (i : Fin 6) : PrefixTree :=\n  match i.val with\n";
   for(let i=0;i<6;i++)literals+="  | "+i+" => "+tree(per(s,i))+"\n";
   literals+="  | _ => .empty\n\n"+
    "def pAt"+s+" (i : Fin 6) : List (List Nat) := members (pTree"+s+" i)\n\n"+
    "def pForest"+s+" (i : Fin 6) : Forest := .leaf (pTree"+s+" i)\n\n";
 }
 literals+="def terminalRows (i : Fin 6) : List (List Nat) :=\n  match i.val with\n";
 for(let i=0;i<6;i++)literals+="  | "+i+" => "+j(per(36,i))+"\n";
 literals+="  | _ => []\n\n"+
   "def allTerminalRows : List (List Nat) := "+j(sorted(saved.nodes.filter(n=>n.phase===36).map(n=>n.prefix)))+"\n\n";
 literals+="end "+ns+"\n";files[pre+"Literals"]=literals;
 const claim=(s,src,r)=>"forestStepClaim "+s+" ("+src+")\n"+
   "      (pForest"+(s+1)+" "+r+") (oneGuard "+(s+1)+")";
 let pieces=0;
 for(let i=0;i<6;i++){
   let source=head([pre+"Literals"]);
   for(let s=27;s<=35;s++){
     const rows=per(s,i),chunks=[];
     for(let n=0;n<rows.length;n+=32)chunks.push(rows.slice(n,n+32));
     const names=chunks.map((_,k)=>"part"+s+"_"+i+"_"+k);
     for(let k=0;k<chunks.length;k++){
       const name=names[k];
       source+="def "+name+" : List (List Nat) := "+j(chunks[k])+"\n\n"+
        "theorem "+name+"_ok :\n    "+claim(s,name,fin(i))+
        " := by\n  decide +kernel\n\n#print axioms "+name+"_ok\n\n";
       partitions.push({phase:s,root:i,part:k,name,rows:chunks[k],count:chunks[k].length});
       pieces++;
     }
     const rowsExpr=names.length?names.join(" ++ "):"[]";
     source+="theorem source_rows"+s+"_"+i+" :\n    pAt"+s+" "+fin(i)+"="+rowsExpr+" := by\n  rfl\n\n"+
       "theorem step"+s+"_"+i+" :\n    "+claim(s,"pAt"+s+" "+fin(i),fin(i))+" := by\n"+
       "  unfold forestStepClaim\n  intro eta\n  rewrite [source_rows"+s+"_"+i+"]\n";
     if(!names.length)source+="  rfl\n";
     else if(names.length===1)source+="  exact "+names[0]+"_ok eta\n";
     else{
       const nested=names.slice().reverse().reduce((t,n)=>t?"And.intro ("+n+"_ok eta) ("+t+")":n+"_ok eta","");
       source+="  simpa only [List.all_append,Bool.and_eq_true,and_assoc] using\n    ("+nested+")\n";
     }
     source+="\n#print axioms step"+s+"_"+i+"\n\n";
   }
   source+="end "+ns+"\n";files[pre+"Steps"+i]=source;
 }
 const dispatch=names=>"  rcases i with ⟨i,hi⟩\n"+
   "  have hi_cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega\n"+
   "  rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl\n"+
   names.map(n=>"  · exact "+n+"\n").join("");
 let aggregate=head(Array.from({length:6},(_,i)=>pre+"Steps"+i));
 for(let s=27;s<=35;s++){
   aggregate+="theorem step"+s+" (i : Fin 6) :\n    "+claim(s,"pAt"+s+" i","i")+" := by\n"+
     dispatch(Array.from({length:6},(_,i)=>"step"+s+"_"+i))+
     "\n#print axioms step"+s+"\n\n";
 }
 aggregate+="theorem seed_mem : ∀ i : Fin 6, seed i∈pAt27 i := by\n  decide +kernel\n\n"+
   "theorem previous_endpoint_cover :\n    "+previous+".allTerminalRows.all (fun q => decide (q∈seedRows))=true := by\n  decide +kernel\n\n"+
   "theorem previous_endpoint_mem (q : List Nat)\n"+
   "    (hq : q∈"+previous+".allTerminalRows) : q∈seedRows := by\n"+
   "  exact of_decide_eq_true (List.all_eq_true.mp previous_endpoint_cover q hq)\n\n"+
   "theorem endpoint36_subset :\n    ∀ i : Fin 6, (pAt36 i).all (fun q => decide (q∈terminalRows i))=true := by\n  decide +kernel\n\n"+
   "theorem terminalRows_subset_all :\n    ∀ i : Fin 6, (terminalRows i).all (fun q => decide (q∈allTerminalRows))=true := by\n  decide +kernel\n\n"+
   "theorem terminal_mem (i : Fin 6) (q : List Nat)\n    (hq : q∈pAt36 i) : q∈terminalRows i := by\n"+
   "  exact of_decide_eq_true (List.all_eq_true.mp (endpoint36_subset i) q hq)\n\n"+
   "theorem terminal_mem_all (i : Fin 6) (q : List Nat)\n    (hq : q∈terminalRows i) : q∈allTerminalRows := by\n"+
   "  exact of_decide_eq_true (List.all_eq_true.mp (terminalRows_subset_all i) q hq)\n\n";
 const names=["seed_mem","previous_endpoint_cover","previous_endpoint_mem","endpoint36_subset","terminalRows_subset_all","terminal_mem","terminal_mem_all"];
 if(saved.counts.terminal_nodes===0){
   aggregate+="theorem empty36 : ∀ i : Fin 6, pAt36 i=[] := by\n  decide +kernel\n\n"+
     "theorem allTerminalRows_empty : allTerminalRows=[] := by\n  rfl\n\n";
   names.push("empty36","allTerminalRows_empty");
 }
 for(const n of names)aggregate+="#print axioms "+n+"\n";
 aggregate+="end "+ns+"\n";files[pre+"Finite"]=aggregate;
 const traces=new Map();
 for(const w of saved.witnesses){
   const k=j(w.edge_ids);
   if(!traces.has(k)){
     const es=w.edge_ids.map(id=>saved.edges[id]);
     if(es.length!==9 || es[0].source_id!==w.root ||
       es.some((e,n)=>e.phase!==27+n || e.target_id===null ||
         (n>0&&es[n-1].target_id!==e.source_id)))throw Error("saved witness structure");
     traces.set(k,{root:w.root,rows:[saved.nodes[es[0].source_id].prefix,...es.map(e=>saved.nodes[e.target_id].prefix)],
       inlets:es.map(e=>e.eta),context_ids:[]});
   }
   traces.get(k).context_ids.push(w.context_id);
 }
 if(traces.size){
   const ws=[...traces.values()];
   let witness=head([pre+"Finite"]);
   witness+="/-- Saved local edge paths assert no full cap existence. -/\n"+
    "def witnessRoots : List Nat := "+j(ws.map(w=>w.root))+"\n\n"+
    "def witnessRows : List (List (List Nat)) := "+j(ws.map(w=>w.rows))+"\n\n"+
    "def witnessInlets : List (List Nat) := "+j(ws.map(w=>w.inlets))+"\n\n"+
    "def witnessCheck (i : Nat) : Bool :=\n"+
    "  let qs := witnessRows.getD i []\n  let cs := witnessInlets.getD i []\n"+
    "  decide (qs.length=10) && decide (cs.length=9) &&\n"+
    "    decide (qs.getD 0 []=seedRows.getD (witnessRoots.getD i 0) []) &&\n"+
    "    cs.all (fun c => decide (c≤1)) &&\n"+
    "    (List.range 9).all (fun n =>\n"+
    "      partialEdgeB (27+n) (qs.getD n []) (qs.getD (n+1) []) (cs.getD n 0) &&\n"+
    "        oneGuard (28+n) (qs.getD (n+1) []))\n\n";
   for(let off=0;off<ws.length;off+=32){
     const n=Math.min(32,ws.length-off);
     witness+="theorem witnesses_"+off+" :\n    ∀ i : Fin "+n+", witnessCheck ("+off+"+i.val)=true := by\n  decide +kernel\n\n"+
       "#print axioms witnesses_"+off+"\n\n";
   }
   witness+="end "+ns+"\n";files[pre+"Witnesses"]=witness;
 }
 return {files,partitions,witness_bindings:[...traces.values()],
   counts:{modules:Object.keys(files).length,closed_parts:pieces,root_phase_steps:54,saved_bit_obligations:saved.counts.bit_obligations,witnesses:traces.size},
   status:"SOURCE_ONLY_NOT_INVOKED",
   data_only:"Exact saved row/edge/context projection. No recurrence, edge predicate, guard or classifier is evaluated by this generator."};
}
