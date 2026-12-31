return function(I,H){
 const C=[];const ck=(n,v,d=null)=>C.push({name:n,pass:!!v,detail:d});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function decl(s,k,n){const re=new RegExp("^(?:(?:private|protected|noncomputable)\\s+)*"+k+"\\s+"+n+"\\b","m"),m=re.exec(s);if(!m)throw Error(n);const end=/^(?:(?:private|protected|noncomputable)\s+)*(?:def|theorem|lemma|namespace|end)\b/gm;end.lastIndex=m.index+m[0].length;const e=end.exec(s);return s.slice(m.index,e?e.index:s.length).trimEnd().replace(/\/--[\s\S]*$/,"").trimEnd();}
 function parts(s){let out=[],st=[],a=0;const op={"(":")","[":"]","{":"}","⟨":"⟩"};for(let i=0;i<s.length;i++){if(op[s[i]])st.push(op[s[i]]);else if(st.length&&s[i]===st[st.length-1])st.pop();else if(s[i]==="∧"&&!st.length){out.push(s.slice(a,i).trim());a=i+1;}}out.push(s.slice(a).trim());if(st.length)throw Error("unbalanced");return out;}
 const old=I.original.plan;
 for(const [label,B,nodes,edges,providers,pending,ths,ds] of [["core",I.core,27,42,26,0,1,0],["wrapper",I.wrapper,128,197,124,3,2,2]]){
  const P=B.plan,T=P.targets[0],names=Object.keys(P.providers),s=B.source;
  ck(label+" source/full/import pins",eq(H.pin(s),T.source)&&eq(H.pin(B.full_audit),T.audit)&&eq(H.pin(B.imported_audit),T.imported_audit));
  ck(label+" target counts",T.full_theorems===ths&&T.predicate_bodies===ds&&B.contracts.theorems.length===ths&&B.contracts.definitions.length===ds);
  ck(label+" accepted and pending counts",names.length===providers&&Object.keys(P.pending_providers).length===pending);
  for(const n of names)ck(label+" literal accepted row "+n,eq(P.providers[n],old.providers[n]));
  const imports=[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);ck(label+" actual import header",eq(imports,T.imports)&&eq(imports,P.graph[T.module]));
  const seen=new Set(),active=new Set();function visit(n){if(P.standard_roots.includes(n)||seen.has(n))return;if(active.has(n))throw Error("cycle");if(!P.graph[n])throw Error("missing "+n);active.add(n);for(const x of P.graph[n])visit(x);active.delete(n);seen.add(n);}visit(T.module);
  ck(label+" minimal exact reachable nodes",seen.size===nodes&&Object.keys(P.graph).length===nodes&&P.node_count===nodes&&P.reachable_node_count===nodes);
  ck(label+" exact project edges",Object.values(P.graph).reduce((a,x)=>a+x.filter(n=>!P.standard_roots.includes(n)).length,0)===edges&&P.project_import_edges===edges);
  ck(label+" minimal closure equals order",eq(P.minimal_target_closures[T.module],P.topological_order)&&P.topological_order.every(n=>seen.has(n)));
  const pos=Object.fromEntries(P.topological_order.map((x,i)=>[x,i]));ck(label+" topological unique",Object.keys(pos).length===nodes);
  for(const[n,es]of Object.entries(P.graph))for(const e of es)if(!P.standard_roots.includes(e))ck(label+" ordered "+n+" -> "+e,pos[e]<pos[n]);
  const queries=[...B.contracts.theorems,...B.contracts.definitions].map(x=>x.name);
  for(const[n,txt]of [["source",s],["full",B.full_audit],["imported",B.imported_audit]])ck(label+" "+n+" ordered axiom queries",eq([...txt.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),queries));
  for(const t of B.contracts.theorems){const name=t.name.split(".").pop(),d=decl(s,"theorem",name),h=d.slice(0,d.indexOf(" := by"));ck(label+" complete public type "+name,h===t.literal_header);ck(label+" complete audit type "+name,B.full_audit.includes(h.replace("theorem "+name,"example")+" := by\n  exact _root_."+t.name+" "+t.ordered_application));}
  for(const d of B.contracts.definitions){const name=d.name.split(".").pop(),a=decl(s,"def",name),body=a.slice(a.indexOf(" : Prop :=\n")+11);ck(label+" exact predicate body "+name,body===d.body);ck(label+" full predicate audit "+name,B.full_audit.includes(name+" "+d.application+" =\n    ("+body.trimStart()+") := rfl"));ck(label+" no helper contamination "+name,!body.includes("private theorem")&&!body.includes("theorem refine_"));}
  ck(label+" no admitted unsafe proof",!/^(?:axiom|unsafe|opaque)\b|\bsorry\b|\badmit\b|by_contra|native_decide/m.test(s));
  ck(label+" explicit source-only target",T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null&&P.native_actions===0&&P.accepted_provider_replays===0);
 }
 const coreNS="Direct196Overflow.BThreeThreeThreeLateExclusion",wrapNS="Direct196Overflow.BTwelveSecondThirteenNineLate",coreMod="P196."+coreNS,S=I.wrapper.source;
 ck("one kernel lookup in selected pair",(I.core.source.match(/decide \+kernel/g)||[]).length===1&&!S.includes("decide +kernel"));
 ck("core has only accepted ForwardPrefix import",eq(I.core.plan.targets[0].imports,["Lean","P196.Direct196Overflow.ForwardPrefix"]));
 ck("no pending namespace opened in core",!I.core.source.includes("Agent107")&&!I.core.full_audit.includes("Agent107"));
 ck("moved actual theorem type expression unchanged",I.core.contracts.theorems[0].literal_header===I.unsplit.contracts.theorems[0].literal_header);
 ck("moved lookup and proof body literal",I.core.source.includes(I.split.moved_literal)&&H.pin(I.split.moved_literal).git_blob===I.split.moved_literal_pin.git_blob);
 let inverse=S.replace("import "+coreMod,"import P196.Direct196Overflow.ForwardPrefix").replace("The separate late333 core consumes the unchanged accepted forward\ninvariant and removes","One lookup in the unchanged accepted forward\ninvariant removes").replace("(_root_."+coreNS+".actual_three_three_three_late_impossible\n          (t-2) R z canZ late firstThree)","(actual_three_three_three_late_impossible (t-2) R z canZ late firstThree)").replace("/-- The entire old inner tuple",I.split.moved_literal+"/-- The entire old inner tuple").replace("end "+wrapNS+"\n","end "+wrapNS+"\n#print axioms "+wrapNS+".actual_three_three_three_late_impossible\n");
 ck("complete split inverse recovers86354639",inverse===I.unsplit.source&&H.pin(inverse).git_blob==="86354639cadd1c3b5c4cfb50df8db790509efd8a");
 ck("original W body pinned",H.pin(I.original.source).git_blob==="965684e957d3cd1529390644f1225b09afaf0992");
 ck("whole old W peer retained",I.original_source_peer.actual.passed===1244&&I.original_source_peer.actual.failed===0);
 const marker="  ∃ (y : Nat → Nat) (K b : Nat) (z : Nat → Nat) (R : Nat),\n",suffix="\n    ) ∧\n    (a=1 → R+1=K ∧ carry (columnSum z R) R=1)";
 const oldW=decl(I.original.source,"def","TwelveSecondThirteenNineEarlierAt"),newW=decl(S,"def","TwelveSecondThirteenNineLateEarlierAt");
 let invW=newW.replace("def TwelveSecondThirteenNineLateEarlierAt","def TwelveSecondThirteenNineEarlierAt").replace(" : Prop :=\n  100≤t-2 ∧\n"," : Prop :=\n").replace(marker+"    (\n",marker);ck("exact inner selected suffix",invW.endsWith(suffix));invW=invW.slice(0,-suffix.length);ck("complete inner predicate inverse",invW===oldW);
 const oldO=decl(I.original.source,"def","ThirteenFiveNineFifteenTwoPredecessorsAt"),newO=decl(S,"def","ThirteenFiveNineFifteenLateTwoPredecessorsAt");
 const invO=newO.replace("def ThirteenFiveNineFifteenLateTwoPredecessorsAt","def ThirteenFiveNineFifteenTwoPredecessorsAt").replace(" : Prop :=\n  105≤t ∧\n"," : Prop :=\n").replace("    TwelveSecondThirteenNineLateEarlierAt (t-3) W a u w","    TwelveSecondThirteenNineEarlierAt (t-3) W a u w");ck("complete original86-field outer inverse",invO===oldO);
 const oldBody=oldW.slice(oldW.indexOf(marker)+marker.length),fields=parts(oldBody),match=S.match(/obtain ⟨(_bBit[\s\S]*?modeZ)⟩ := body/),args=match?match[1].split(",").map(x=>x.trim()):[];
 ck("whole old inner body retained as one conjunct",newW.includes("    (\n"+oldBody+"\n    ) ∧"));
 ck("37 original inner fields and ordered projections",fields.length===37&&args.length===37&&args[30]==="canZ"&&args[36]==="modeZ");
 ck("actual canonical clock field30",fields[30]==="Canonical (orbit 196 (t-2)) z R");
 ck("both original NG and G branches remain",fields[36].includes("NoOverflow")&&fields[36].includes("OverflowTail")&&newW.includes("∃ p j c f h : Nat")&&newW.includes("p≤j"));
 ck("same original inner witnesses reused",S.includes("have retained := body")&&S.includes("y,K,b,z,R,retained,selected"));
 ck("same original outer W and earlier tuple reused",S.includes("(t-3) W a u w oldEarlier (by omega)")&&S.includes("y,K,z,R,w,W,a,k,oldBody,selected"));
 ck("no actual ancestry reselection",!S.includes("previous_columns")&&!S.includes("canonical_unique"));
 ck("correct actual older-time core call",S.includes("(t-2) R z canZ late firstThree"));
 ck("correct nongrowing head and growing projections",S.includes("nongrowing.2.2.1")&&S.includes("⟨growing.2.1,growing.2.2.1⟩"));
 for(const b of [0,1]){const row=[3,3,3,6+3*b-2,15-10*b];ck("a1 old NG row b"+b,eq(row,b?[3,3,3,7,5]:[3,3,3,4,15]),row);}
 ck("clock W102 vs101",Math.max(0,102-2)===100&&Math.max(0,101-2)<100);
 ck("outer105 vs104",Math.max(0,Math.max(0,105-3)-2)===100&&Math.max(0,Math.max(0,104-3)-2)<100);
 ck("original pending135915 literal",eq(I.wrapper.plan.pending_providers["P196.Direct196Overflow.BThirteenFiveNineFifteenReturn"],old.pending_providers["P196.Direct196Overflow.BThirteenFiveNineFifteenReturn"]));
 ck("original pendingW target literal",eq(I.wrapper.plan.pending_providers[old.targets[0].module],old.targets[0]));
 ck("core pending row literal in wrapper",eq(I.wrapper.plan.pending_providers[coreMod],I.core.plan.targets[0]));
 for(const[n,e]of Object.entries(old.graph))ck("wrapper inherited graph literal "+n,eq(I.wrapper.plan.graph[n],e));
 const A={};for(const a of I.accepted_api_sources){A[a.module]=a.body;const p=H.pin(a.body);ck("complete accepted API "+a.module,p.bytes===a.row.source.bytes&&p.sha256===a.row.source.sha256&&p.git_blob===a.row.source.git_blob);ck("accepted API imports "+a.module,eq([...a.body.matchAll(/^import (.+)$/gm)].map(x=>x[1]),a.row.imports));}
 const fwd=A["P196.Direct196Overflow.ForwardPrefix"];ck("exact late invariant signature",fwd.includes("theorem late_prefix_mem (t L : Nat) (d : Nat → Nat)\n    (hcan : Canonical (orbit 196 t) d L) (ht : 100 ≤ t) :\n    3 ≤ L ∧\n      Mem Agent124.FwdW3.fset (wordPrefix (columnSum d L) 3)"));
 ck("accepted membership expression",A["P196.Agent124ForwardInvariant.Agent124Forward"].includes("def Mem (t : CodeTree) (w : List Nat) : Prop := (lookupC t (wordCode w)).isSome = true"));
 ck("accepted base19 marker1 wordCode",A["P196.Agent117P2641.Agent124CodeCert"].includes("def codeStep (a d : Nat) : Nat := 19 * a + d")&&A["P196.Agent117P2641.Agent124CodeCert"].includes("wordCode w = w.foldl codeStep 1"));
 const D={};for(const k of ["A124W3Tree","A124W3Data000","A124W3Data001"])for(const m of A["P196.Agent124ForwardInvariant."+k].matchAll(/^def (fset|leaf\d+) : CodeTree := (.+)$/gm))D[m[1]]=m[2];
 function parse(t){const tok=t.match(/\.node|\.empty|leaf\d+|\d+|[()]/g);let i=0;function one(){const x=tok[i++];if(x==="("){const y=one();if(tok[i++]!==")")throw Error("paren");return y;}if(x===".empty")return{empty:true};if(x===".node"){const key=Number(tok[i++]),rank=Number(tok[i++]);return{key,rank,left:one(),right:one()};}if(/^leaf\d+$/.test(x))return{ref:x};throw Error("token");}const n=one();if(i!==tok.length)throw Error("trailing");return n;}
 const key=[3,3,3].reduce((x,y)=>19*x+y,1),trace=[];let node=parse(D.fset),answer=null,steps=0;
 for(;;){if(++steps>100)throw Error("bound");if(node.ref){trace.push({alias:node.ref});node=parse(D[node.ref]);continue;}if(node.empty){trace.push({terminal:"none"});break;}const direction=key<node.key?"left":key>node.key?"right":"equal";trace.push({key:node.key,rank:node.rank,direction});if(direction==="equal"){answer=node.rank;break;}node=node[direction];}
 ck("single exact existing-data lookup8002 absent",key===8002&&answer===null,trace);ck("saved exact lookup trace",eq(trace,I.lookup.trace));
 ck("kernel check not executed",I.lookup.kernel_lookup_in_new_source==="decide +kernel; NOT_RUN");
 ck("bounded current scope claim",I.dedup.new_scope_comment.id===8236328395&&I.dedup.exact_code.total_count===0&&I.dedup.exact_issues.total_count===0);

 const T=I.transport,BR=I.original124_transport.rows,CP=I.core.plan.providers;
 ck("all26 exact transport rows",T.rows.length===26&&new Set(T.rows.map(r=>r.module)).size===26&&Object.keys(CP).every(n=>T.rows.some(r=>r.module===n)));
 for(const r of T.rows){
  ck("literal original transport "+r.module,eq(r,BR.find(b=>b.module===r.module)));
  ck("source/object pins join accepted26 "+r.module,["source","object"].every(k=>{const a=r[k+"_transport"].raw_pin,b=CP[r.module][k];return a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;}));
  ck("original Actions route "+r.module,r.source_transport.kind==="actions_artifact_member"&&r.object_transport.kind==="actions_artifact_member"&&r.source_transport.archive==="original334_actions"&&r.object_transport.archive==="original334_actions");
 }
 ck("26 source/object totals exact",T.rows.reduce((n,r)=>n+r.source_transport.raw_pin.bytes,0)===461166&&T.rows.reduce((n,r)=>n+r.object_transport.raw_pin.bytes,0)===26342944);
 ck("core route acquisition explicitly absent",T.archive_acquisition===false&&T.object_acquisition===false&&T.source_status==="SOURCE_ONLY_UNCOMPILED");

 return {schema:"p196-w333-late-split-author-checks.v1",status:C.every(x=>x.pass)?"PASS_SOURCE_API_METADATA_KERNEL_NATIVE_PENDING":"AUTHOR_FINDINGS",passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass).length,checks:C,kernel_status:"NOT_RUN",native_actions:0,provider_replays:0,closure_recomputation:0};
};