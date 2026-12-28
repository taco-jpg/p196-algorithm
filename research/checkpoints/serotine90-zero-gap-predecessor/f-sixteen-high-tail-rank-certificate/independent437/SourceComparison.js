function compareFSixteenHighTail437(X,U,decl,audits){
 const obs=[];
 const norm=s=>s.replace(/\s+/g," ").trim();
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const must=(c,msg)=>{if(!c)throw Error(msg);};
 const check=(id,topic,f)=>{try{const detail=f();obs.push({id,topic,pass:true,detail:detail??"Exact"});}catch(e){obs.push({id,topic,pass:false,error:String(e.message??e)});}};
 const identity=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob,sha256:r.sha256});
 const authentic=w=>must(same(U.rawIdentity(U.utf8Encode(w.body,33554432)),identity(w.record??w)),"Whole identity mismatch");
 const I=JSON.parse(X.author.input.body),get=k=>I.pool[I.roles[k]],S=get("source").body,A=get("audit").body;
 const P=JSON.parse(get("projection").body),R=JSON.parse(get("preparation_result").body),M=JSON.parse(get("map").body),V=JSON.parse(get("inverse").body);
 const endpointNames=["checked_fast_rows","checked_rows","checked_widths","checked_initials","lookup_tail_eighteen","lookup_tail_fourteen","lookup_tail_sixteen","numeric_after_ten_no_high_tail"];
 const E=endpointNames.map(n=>decl(S,n)),AU=audits(A);
 const block=(s,n)=>{const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b","m").exec(s);must(m,"Missing declaration "+n);const j=m.index+m[0].length,k=s.slice(j).search(/^(?:private (?:theorem|def) |theorem |def |example\b|#print\b|end\b|\/-)/m);return s.slice(m.index,k<0?s.length:j+k).trim();};
 const rhs=(s,n)=>{const b=block(s,n),i=b.indexOf(":=");must(i>=0,"Missing definition delimiter");return b.slice(i+2).trim();};
 check("01","Complete frozen input and all17 whole bodies",()=>{
  for(const w of Object.values(X.author))authentic(w);
  authentic(X.manual);authentic(X.history);
  for(const w of Object.values(X.parsers))authentic(w);
  must(Object.keys(I.pool).length===17&&I.body_count===17,"Pool count");
  for(const [sha,w] of Object.entries(I.pool)){authentic(w);must(w.computed_git_blob===sha,"Pool key mismatch");}
  must(same(identity(get("source")),identity(X.selected.source))&&same(identity(get("audit")),identity(X.selected.audit)),"Selected identity");
  return{body_count:17,source:X.selected.source.computed_git_blob,audit:X.selected.audit.computed_git_blob};
 });
 check("02","Exact canonical imports, module and proof boundary",()=>{
  const imports=[...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
  must(same(imports,["P196.Agent104P620Witness.FastInverse","P196.Direct196Nongrowth.EarlierFiveAncestryCuts"]),"Imports");
  must(S.includes("namespace "+M.module)&&A.startsWith("import "+M.module+"\n"),"Module binding");
  const code=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  must(!/\bsorry\b|\badmit\b|\bnative_decide\b|^\s*(?:axiom|unsafe)\b/m.test(code),"Unexpected proof escape");
  return "Ordinary decide obligations remain source-only.";
 });
 check("03","Three exact roots and open tail-nine boundary",()=>{
  must(same(P.roots,X.required.roots.map(x=>x.word))&&same(M.roots,X.required.roots),"Root identity/order");
  must(norm(rhs(S,"highTailRoots"))==="[[12,16,4,9,18], [12,16,4,9,14], [12,16,4,9,16]]","Root source");
  must(!P.roots.some(w=>same(w,[12,16,4,9,9])),"Open root incorrectly selected");
 });
 check("04","Saved projection and preparation counts, no recomputation",()=>{
  must(P.source==="acdf41c521d35a9915bd6fd1cbf74cb6f2fee4ff"&&P.source_bytes===12438979,"Original saved source");
  must(P.nodes.length===134&&P.missing.length===0&&R.ordered_nodes.length===134,"Saved count");
  must(same(R.counts,{nodes:134,edges:150})&&R.failed_widths.length===0,"Saved preparation outcome");
  must(R.inverse_calls===0&&R.rank_propagation===0&&R.graph_traversal===0,"Saved operation counters");
  return "Counts and width status are copied saved evidence; width predicates and ranks are not recalculated.";
 });
 check("05","Literal saved words, ranks, parent lists and row identifiers",()=>{
  const byWord=new Map(P.nodes.map(x=>[JSON.stringify(x.word),x]));must(byWord.size===134,"Repeated saved word");
  let edges=0;
  for(const n of R.ordered_nodes){
   const z=byWord.get(JSON.stringify(n.word));must(z,"Missing literal word");
   must(n.rank===z.rank&&n.saved_row===z.row.r&&same(n.parents,z.row.predecessors),"Saved data mismatch");
   must(same(z.row.target,z.word),"Saved target mismatch");edges+=n.parents.length;
  }
  must(edges===150,"Literal edge-list count");
  return "Static equality/counting only; no relation evaluation or rank recurrence.";
 });
 check("06","Exact concrete tree and aggregate proof rendering",()=>{
  must(rhs(S,"rankTree")===R.rank_tree_lean,"Tree rendering");
  must(norm(E[0].proof)===norm("by exact "+R.checked_fast_rows_proof),"Aggregate rendering");
 });
 check("07","134 exact private row declarations",()=>{
  const names=[...S.matchAll(/^private theorem (fast_row_\d{3})\b/gm)].map(x=>x[1]);
  must(names.length===134&&M.private_fast_rows.length===134,"Private count");
  for(let i=0;i<134;i++){
   const name="fast_row_"+String(i).padStart(3,"0"),n=R.ordered_nodes[i],d=decl(S,name),m=M.private_fast_rows[i];
   must(names[i]===name&&m.name===name&&same(m.word,n.word)&&m.saved_rank===n.rank&&m.saved_row===n.saved_row&&m.pivot===n.pivot,"Private map");
   must(d.args.length===0&&norm(d.result)===`checkRow rankTree SevenColumn.fastPrefixPredecessors [${n.word.join(",")}] ${n.rank} = true`,"Private row type");
   must(norm(d.proof)==="by decide","Private proof is not ordinary decide");
  }
  return "134 source obligations read; zero obligations executed.";
 });
 check("08","Independent tree/proof syntax correspondence",()=>{
  const t=R.rank_tree_lean;let k=0;
  const ws=()=>{while(/\s/.test(t[k]??"")&&k<t.length)k++;};
  const eat=x=>{ws();must(t.slice(k,k+x.length)===x,"Tree token "+x);k+=x.length;};
  const nat=()=>{ws();const m=/^\d+/.exec(t.slice(k));must(m,"Tree Nat");k+=m[0].length;return Number(m[0]);};
  const tree=()=>{ws();if(t[k]==="("){k++;const v=tree();eat(")");return v;}if(t.slice(k,k+14)==="RankTree.empty"){k+=14;return null;}eat("RankTree.node");const pivot=nat();eat("[");const word=[];ws();if(t[k]!=="]"){word.push(nat());ws();while(t[k]===","){k++;word.push(nat());ws();}}eat("]");const rank=nat(),left=tree(),right=tree();return{pivot,word,rank,left,right};};
  const tr=tree();ws();must(k===t.length,"Tree trailing text");
  const q=R.checked_fast_rows_proof;let j=0;const qw=()=>{while(/\s/.test(q[j]??"")&&j<q.length)j++;};const qe=x=>{qw();must(q.slice(j,j+x.length)===x,"Proof token "+x);j+=x.length;};
  const proof=()=>{qw();if(q.slice(j,j+10)==="True.intro"){j+=10;return null;}qe("⟨");const left=proof();qe(",");qw();const m=/^fast_row_(\d{3})/.exec(q.slice(j));must(m,"Proof row");j+=m[0].length;qe(",");const right=proof();qe("⟩");return{row:Number(m[1]),left,right};};
  const pr=proof();qw();must(j===q.length,"Proof trailing text");const seen=new Set();
  const zip=(a,b)=>{if(a===null||b===null){must(a===null&&b===null,"Empty shape");return;}const n=R.ordered_nodes[b.row];must(n&&!seen.has(b.row),"Row use");seen.add(b.row);must(a.pivot===n.pivot&&same(a.word,n.word)&&a.rank===n.rank,"Tree/row term");zip(a.left,b.left);zip(a.right,b.right);};
  zip(tr,pr);must(seen.size===134,"Unmatched node");
  return "Syntax-tree zipper only; no predecessor graph traversal, sorting, lookup evaluation or rank computation.";
 });
 check("09","Whole public interface arities and audit types",()=>{
  must(E.length===8&&AU.length===8&&same(E.map(d=>d.args.length),X.required.public_arities),"Public arities");
  for(let i=0;i<E.length;i++){
   const d=E[i],a=AU[i],m=M.endpoints[i];
   must(d.name===m.name&&d.args.length===m.arity,"Endpoint map");
   must(norm(d.header)===norm(a.header)&&norm(d.result)===norm(a.result),"Full audit type "+d.name);
   must(norm(a.proof)===[d.name,...d.args].join(" "),"Full audit application "+d.name);
  }
  must(same(E[7].args,["n","t","hn","ht","d","L","hd","hL"]),"Full8 argument order");
 });
 check("10","Eight exact unexecuted axiom queries",()=>{
  const queries=[...A.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  must(same(queries,endpointNames.map(x=>M.module+"."+x)),"Audit query list");
  return "Queries present; no query or native audit run.";
 });
 check("11","Complete enumeration direction and exact existing contracts",()=>{
  for(const c of X.contracts)must(norm(decl(get(c.role).body,c.name).type)===norm(c.type),"Provider contract "+c.name);
  must(norm(E[1].proof)===norm(`by exact checkedRows_of_complete_enumeration
    (tree := rankTree) (pred := SevenColumn.prefixPredecessors)
    (fast := SevenColumn.fastPrefixPredecessors) checked_fast_rows
    (fun p q h => (SevenColumn.fastPrefixPredecessors_mem_iff (p := p) (s := q)).mpr h)`),"Complete enumeration transport");
  must(norm(E[1].result)==="CheckedRows rankTree SevenColumn.prefixPredecessors","Original relation target");
 });
 check("12","Width and initial obligations remain complete",()=>{
  must(norm(E[2].result)==="rankTree.All (fun w _r => w.length = 5 ∧ P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w = true)","Whole width result");
  must(norm(E[3].result)==="highTailRoots.all (checkInitial rankTree 9) = true","Initial result");
  must(norm(E[2].proof)==="by decide"&&norm(E[3].proof)==="by decide","Width/initial proofs");
 });
 check("13","Three public lookup claims remain 0/9/9",()=>{
  for(let i=0;i<3;i++){const r=X.required.roots[i],d=E[i+4];must(norm(d.result)===`lookup rankTree [${r.word.join(",")}] = some ${r.rank}`&&norm(d.proof)==="by decide","Lookup claim");}
 });
 check("14","Exact positive-age full8 mathematical conclusion",()=>{
  must(norm(E[7].header)==="(n t : Nat) (hn : 0 < n) (ht : 10 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)","Full8 header");
  must(norm(E[7].result)==="¬ (wordPrefix (columnSum d L) 5 ∈ highTailRoots)","Conclusion");
 });
 check("15","Exact twelve-operand canonical ancestry application",()=>{
  must(same(M.actual_call.ordered_arguments,["rankTree","checked_rows","checked_widths","n","hn","t","d","L","r","hd","hL","hr"])&&M.actual_call.arity===12,"Actual map");
  must(norm(E[7].proof)===norm(`by intro hbad
    have hc := (List.all_eq_true.mp checked_initials)
      (wordPrefix (columnSum d L) 5) hbad
    obtain ⟨r, hr, hr9⟩ := checkInitial_sound hc
    have htime :=
      P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_time_le_rank
        rankTree checked_rows checked_widths n hn t d L r hd hL hr
    exact rank_age_conflict t r ht hr9 htime`),"Actual proof composition");
 });
 check("16","Only one new two-Nat scalar implication",()=>{
  const d=decl(S,"rank_age_conflict");
  must(same(d.args,["t","r","ht","hr","htr"])&&norm(d.header)==="(t r : Nat) (ht : 10 ≤ t) (hr : r ≤ 9) (htr : t ≤ r)"&&d.result==="False","Scalar inlets");
  must(norm(d.proof)==="by omega","Scalar proof form");
  const all=[...S.matchAll(/^private theorem (\w+)\b/gm)].map(x=>x[1]);must(all.length===135,"Unexpected private declarations");
  return "Manually assessed linear contradiction; omega not run.";
 });
 check("17","Complete source/audit creation inverse in both directions",()=>{
  must(same(V.counts,{pairs:2,stages:2,positions:2,whole_bodies:3}),"Inverse counts");
  for(const [sha,w] of Object.entries(V.pool)){authentic(w);must(w.computed_git_blob===sha,"Inverse pool identity");}
  const apply=(body,edits)=>{let out=body;for(const e of edits){must(out.slice(e.position,e.position+e.delete_text.length)===e.delete_text,"Edit deletion");out=out.slice(0,e.position)+e.insert_text+out.slice(e.position+e.delete_text.length);}return out;};
  for(const pair of V.pairs){let current=V.pool[pair.initial].body;for(const s of pair.stages){must(current===V.pool[s.before].body,"Stage before");const next=apply(current,s.forward);must(next===V.pool[s.after].body,"Stage after");must(apply(next,s.reverse)===current,"Reverse body");current=next;}must(current===V.pool[pair.final].body,"Final body");}
  must(V.pool[X.selected.source.computed_git_blob].body===S&&V.pool[X.selected.audit.computed_git_blob].body===A,"Inverse selections");
 });
 check("18","Author first outcome and exact history preserved without replay",()=>{
  const r=JSON.parse(X.author.checks.body),h=JSON.parse(get("history").body),a=JSON.parse(X.author.intent.body);
  must(same(r.summary,{total:12,passed:12,failed:0}),"Author first outcome");
  must(a.input.computed_git_blob===X.author.input.record.computed_git_blob&&a.selected.source.computed_git_blob===X.selected.source.computed_git_blob&&a.selected.audit.computed_git_blob===X.selected.audit.computed_git_blob,"Author intent joins");
  must(h.data_preparation.run.invocations===1&&h.source_changes_after_first.length===0,"Preserved history");
  return "Author12 and saved preparation were read, not invoked.";
 });
 check("19","Independent manual disclosure and source-only scope",()=>{
  const m=JSON.parse(X.manual.body);must(m.topics.length===16,"Manual topics");
  must(Object.values(m.operations).every(x=>x===0),"Forbidden operation counters");
  must(X.scope.task==="p196-r179-437-F16-high-tail-rank-independent-peer"&&X.scope.fence===1,"Peer scope");
 });
 const passed=obs.filter(x=>x.pass).length;
 return{schema:"P196_F16_HIGH_TAIL_INDEPENDENT437_OBSERVATIONS_V1",status:passed===obs.length?"PASS_SOURCE_DATA_API_ONLY":"FAIL_SOURCE_OBSERVATION",summary:{total:obs.length,passed,failed:obs.length-passed},observations:obs,selected:X.selected,operations:{independent_static_comparison:1,author_checker:0,saved_builder:0,row_evaluation:0,width_predicate_evaluation:0,inverse:0,rank_propagation:0,native:0,lean:0,ancestor_replay:0},qualification:"These are static source/data/API observations, not Lean validation or independent recomputation of the saved ranks."};
}