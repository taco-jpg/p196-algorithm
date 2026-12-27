function generateResidual27Finite(saved) {
 const ns="W20ScalarT240.Terminal22Selected16ResidualThrough27";
 const pre="Terminal22Selected16ResidualThrough27";
 const files={};
 const j=x=>JSON.stringify(x);
 const lt=(a,b)=>{for(let k=0;k<a.length;k++)if(a[k]!==b[k])return a[k]-b[k];return 0;};
 const sorted=rows=>rows.slice().sort(lt);
 const tree=rows=>{
   if(!rows.length)return "(.empty)";
   const m=Math.floor(rows.length/2);
   return "(.node "+tree(rows.slice(0,m))+" "+j(rows[m])+" "+tree(rows.slice(m+1))+")";
 };
 const pairs=(s,i,c)=>sorted(saved.nodes.filter(n=>n.phase===s&&
   n.contexts.some(pair=>pair[0]===i&&pair[1]===c)).map(n=>n.prefix));
 const seeds=saved.seed_context_summaries.map(x=>x.prefix);
 const code=saved.seed_context_summaries.map(x=>{
   const a=x.codes.filter(c=>c.status==="SURVIVES_THROUGH27");
   if(a.length!==1)throw Error("expected one observed survivor code per seed");
   return a[0].code;
 });
 const head=imports=>imports.map(x=>"import P196.W20ScalarT240."+x).join("\n")+
   "\n\nnamespace "+ns+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest\n"+
   "open Terminal22Preimage171Earlier\n"+
   "set_option autoImplicit false\nset_option Elab.async false\n"+
   "set_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n";
 const fin=i=>"(⟨"+i+", by decide⟩ : Fin 6)";
 let literals=head([pre+"Guard"]);
 literals+="/-- Exact six retained residual heads. These literals carry no exclusion premise. -/\n"+
   "def seedRows : List (List Nat) := "+j(seeds)+"\n\n"+
   "def seed (i : Fin 6) : List Nat := seedRows.getD i.val []\n\n"+
   "def survivingCode (i : Fin 6) : Nat :=\n  if i.val<2 then 4 else 5\n\n";
 for(let s=22;s<=27;s++){
   if(s===22)literals+="def pTree22 (i : Fin 6) (_code : Fin 8) : PrefixTree :=\n"+
     "  .node .empty (seed i) .empty\n\n";
   else{
     literals+="def pTree"+s+" (i : Fin 6) (code : Fin 8) : PrefixTree :=\n  match i.val with\n";
     for(let i=0;i<6;i++){
       const groups=new Map();
       for(let c=0;c<8;c++){
         const rows=pairs(s,i,c),key=j(rows);
         if(!groups.has(key))groups.set(key,{rows,codes:[]});
         groups.get(key).codes.push(c);
       }
       const nonempty=[...groups.values()].filter(x=>x.rows.length);
       let expr=".empty";
       for(const g of nonempty.reverse())expr=
         "if code.val∈("+j(g.codes)+" : List Nat) then "+tree(g.rows)+" else "+expr;
       literals+="  | "+i+" => "+expr+"\n";
     }
     literals+="  | _ => .empty\n\n";
   }
   literals+="def pAt"+s+" (i : Fin 6) (code : Fin 8) : List (List Nat) :=\n"+
     "  members (pTree"+s+" i code)\n\n"+
     "def pForest"+s+" (i : Fin 6) (code : Fin 8) : Forest :=\n"+
     "  .leaf (pTree"+s+" i code)\n\n";
 }
 literals+="def terminalRows (i : Fin 6) : List (List Nat) :=\n  match i.val with\n";
 for(let i=0;i<6;i++)literals+="  | "+i+" => "+j(pairs(27,i,code[i]))+"\n";
 literals+="  | _ => []\n\n";
 const allTerminals=sorted(saved.nodes.filter(n=>n.phase===27).map(n=>n.prefix));
 literals+="def allTerminalRows : List (List Nat) := "+j(allTerminals)+"\n\nend "+ns+"\n";
 files[pre+"Literals"]=literals;
 const claim=(s,i,c)=>{
  if(s<=24){
   const req=s===22?c+".val%2":s===23?"("+c+".val/2)%2":"("+c+".val/4)%2";
   return "forcedOneStepClaim "+s+" ("+req+") (pAt"+s+" "+i+" "+c+")\n"+
     "      (pForest"+(s+1)+" "+i+" "+c+")";
  }
  return "forestStepClaim "+s+" (pAt"+s+" "+i+" "+c+")\n"+
    "      (pForest"+(s+1)+" "+i+" "+c+") (oneGuard "+(s+1)+")";
 };
 for(let i=0;i<6;i++){
  let src=head([pre+"Literals"]);
  for(let s=22;s<=26;s++){
   src+="theorem step"+s+"_"+i+" :\n    ∀ code : Fin 8,\n    "+claim(s,fin(i),"code")+
     " := by\n  decide +kernel\n\n#print axioms step"+s+"_"+i+"\n\n";
  }
  src+="end "+ns+"\n";files[pre+"Steps"+i]=src;
 }
 const dispatch=(iVar,bodyNames,suffix)=>{
  let t="  rcases "+iVar+" with ⟨i,hi⟩\n"+
   "  have hi_cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega\n"+
   "  rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl\n";
  for(let i=0;i<6;i++)t+="  · exact "+bodyNames[i]+suffix+"\n";
  return t;
 };
 let aggregate=head(Array.from({length:6},(_,i)=>pre+"Steps"+i));
 for(let s=22;s<=26;s++){
   aggregate+="theorem step"+s+" (i : Fin 6) (code : Fin 8) :\n    "+
     claim(s,"i","code")+" := by\n"+
     dispatch("i",Array.from({length:6},(_,i)=>"step"+s+"_"+i)," code")+
     "\n#print axioms step"+s+"\n\n";
 }
 aggregate+="theorem seed_mem (i : Fin 6) (code : Fin 8) : seed i∈pAt22 i code := by\n"+
  "  simp only [pAt22,pTree22,members,List.nil_append,List.append_nil,List.mem_singleton]\n\n"+
  "theorem empty27_of_wrong_code :\n    ∀ i : Fin 6, ∀ code : Fin 8,\n"+
  "      code.val≠survivingCode i → pAt27 i code=[] := by\n  decide +kernel\n\n"+
  "theorem endpoint27_subset :\n    ∀ i : Fin 6, ∀ code : Fin 8,\n"+
  "      (pAt27 i code).all (fun q => decide (q∈terminalRows i))=true := by\n"+
  "  decide +kernel\n\n"+
  "theorem terminalRows_subset_all :\n    ∀ i : Fin 6,\n"+
  "      (terminalRows i).all (fun q => decide (q∈allTerminalRows))=true := by\n"+
  "  decide +kernel\n\n"+
  "theorem terminal_mem (i : Fin 6) (code : Fin 8) (q : List Nat)\n"+
  "    (hq : q∈pAt27 i code) : q∈terminalRows i := by\n"+
  "  exact of_decide_eq_true (List.all_eq_true.mp (endpoint27_subset i code) q hq)\n\n"+
  "theorem terminal_mem_all (i : Fin 6) (q : List Nat)\n"+
  "    (hq : q∈terminalRows i) : q∈allTerminalRows := by\n"+
  "  exact of_decide_eq_true (List.all_eq_true.mp (terminalRows_subset_all i) q hq)\n\n";
 for(const n of ["seed_mem","empty27_of_wrong_code","endpoint27_subset","terminalRows_subset_all","terminal_mem","terminal_mem_all"])
  aggregate+="#print axioms "+n+"\n";
 aggregate+="end "+ns+"\n";files[pre+"Finite"]=aggregate;
 let witness=head([pre+"Finite"]);
 witness+="/-- Saved local traces witness only these five prefix edges, not a full cap. -/\n"+
   "def nodePrefix (n : Nat) : List Nat :=\n  match n with\n";
 for(const n of saved.nodes)witness+="  | "+n.id+" => "+j(n.prefix)+"\n";
 witness+="  | _ => []\n\n"+
   "def traceNodeIds (i : Fin 6) (pattern : Fin 32) : List Nat :=\n  match i.val with\n";
 for(let i=0;i<6;i++){
  const table=Array(32).fill(null);
  for(const p of saved.paths.filter(x=>x.seed===i)){
    const es=p.edge_ids.map(id=>saved.edges[id]);
    const index=es.reduce((n,e,j)=>n+e.eta*2**j,0);
    if(table[index])throw Error("duplicate saved inlet word");
    table[index]=[es[0].source_id,...es.map(e=>e.target_id)];
  }
  if(table.some(x=>!x))throw Error("missing saved inlet word");
  witness+="  | "+i+" => ("+j(table)+" : List (List Nat)).getD pattern.val []\n";
 }
 witness+="  | _ => []\n\n"+
   "def traceRows (i : Fin 6) (pattern : Fin 32) : List (List Nat) :=\n"+
   "  (traceNodeIds i pattern).map nodePrefix\n\n"+
   "def traceInlets (pattern : Fin 32) : List Nat :=\n"+
   "  [pattern.val%2,(pattern.val/2)%2,(pattern.val/4)%2,(pattern.val/8)%2,(pattern.val/16)%2]\n\n"+
   "def traceCheck (i : Fin 6) (pattern : Fin 32) : Bool :=\n"+
   "  let qs := traceRows i pattern\n  let cs := traceInlets pattern\n"+
   "  decide (qs.length=6) && decide (cs.length=5) &&\n"+
   "    decide (qs.getD 0 []=seed i) && cs.all (fun c => decide (c≤1)) &&\n"+
   "    (List.range 5).all (fun j =>\n"+
   "      let q := qs.getD j []\n      let r := qs.getD (j+1) []\n      let c := cs.getD j 0\n"+
   "      partialEdgeB (22+j) q r c && oneGuard (23+j) r &&\n"+
   "        (if j<3 then gateOne ((survivingCode i/2^j)%2) q c else true))\n\n";
 for(let i=0;i<6;i++)witness+="theorem traces_"+i+" :\n    ∀ pattern : Fin 32, traceCheck "+fin(i)+" pattern=true := by\n"+
   "  decide +kernel\n\n#print axioms traces_"+i+"\n\n";
 witness+="theorem all_saved_traces (i : Fin 6) (pattern : Fin 32) :\n"+
   "    traceCheck i pattern=true := by\n"+
   dispatch("i",Array.from({length:6},(_,i)=>"traces_"+i)," pattern")+
   "\n#print axioms all_saved_traces\nend "+ns+"\n";
 files[pre+"Witnesses"]=witness;
 return {files,counts:{modules:Object.keys(files).length,seeds:6,codes:8,source_phases:5,
   closed_step_claims:30,saved_witnesses:saved.paths.length},
   data_only:"Literal projection and source rendering only; no partialRaw/edge/guard evaluation."};
}
