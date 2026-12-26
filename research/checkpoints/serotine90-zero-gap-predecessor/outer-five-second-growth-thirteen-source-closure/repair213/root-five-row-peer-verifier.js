function independentFiveRowReview(input,U){
 const C=[];const check=(name,ok,details)=>{if(!ok)throw new Error(name);C.push({name,pass:true,...(details===undefined?{}:{details})});};
 const need=(ok,msg)=>{if(!ok)throw new Error(msg);};
 const rawId=s=>U.rawIdentity(U.utf8Encode(s)).computed_git_blob;
 const J=JSON.parse(input.journal),A=JSON.parse(input.api),old=input.original,selected=input.selected;
 check("Original source identity",rawId(old)==="ae81e8518039254d34bc42ca0143619cb79798d7");
 check("Selected source identity",rawId(selected)==="a1e3f417cfde612cce04f7634c3698af9a5e6f7c");
 check("Three separate stages",J.source_stages.length===3&&J.source_stages.map(s=>s.edits.length).join(",")==="11824,1,14");
 let current=old;const stages=[];
 for(const stage of J.source_stages){
  need(rawId(current)===stage.before_git_blob,"Stage before identity");
  const parts=[];let end=0,shift=0;
  for(const e of stage.edits){need(e.start>=end&&current.slice(e.start,e.end)===e.before,"Exact stage before span");need(e.after_start===e.start+shift&&e.after_end===e.after_start+e.after.length,"Exact cumulative edit coordinates");parts.push(current.slice(end,e.start),e.after);end=e.end;shift+=e.after.length-e.before.length;}
  parts.push(current.slice(end));const next=parts.join("");need(rawId(next)===stage.after_git_blob,"Stage after identity");
  const rev=[];end=0;for(const e of stage.edits){need(e.after_start>=end&&next.slice(e.after_start,e.after_end)===e.after,"Exact inverse span");rev.push(next.slice(end,e.after_start),e.before);end=e.after_end;}rev.push(next.slice(end));need(rev.join("")===current,"Complete stage inverse");current=next;
  stages.push({name:stage.name,edits:stage.edits.length,before:stage.before_git_blob,after:stage.after_git_blob});
 }
 check("Whole forward and each complete inverse",current===selected,stages);
 const ws=p=>{while(/\s/.test(p.s[p.i]||"")&&p.i<p.s.length)p.i++;};
 const word=p=>{ws(p);const m=/^[A-Za-z_][A-Za-z0-9_.]*/.exec(p.s.slice(p.i));need(!!m,"Identifier at "+p.i);p.i+=m[0].length;return m[0];};
 const token=(p,w)=>{ws(p);need(p.s.startsWith(w,p.i),"Token "+w+" at "+p.i);p.i+=w.length;};
 function balanced(p){ws(p);const start=p.i;need(p.s[p.i]==="(","Parenthesis");let d=0;do{const c=p.s[p.i++];if(c==="(")d++;else if(c===")")d--;need(p.i<=p.s.length,"Balanced boundary");}while(d>0);return p.s.slice(start,p.i);}
 function tree(p){
  ws(p);const start=p.i,wrapped=p.s[p.i]==="(";if(wrapped)p.i++;
  const name=word(p);let node;
  if(name==="StateTree.node"){ws(p);const a=p.i;token(p,"⟨");const stop=p.s.indexOf("⟩",p.i);need(stop>=0,"Pivot close");p.i=stop+1;const pivot=p.s.slice(a,p.i);need(pivot.slice(1,-1).split(",").length===13,"13 pivot fields");node={kind:"node",pivot,left:tree(p),right:tree(p)};}
  else node={kind:name==="StateTree.empty"?"empty":"ref",name};
  if(wrapped)token(p,")");return{...node,raw:p.s.slice(start,p.i)};
 }
 function proof(p){
  ws(p);if(/^\(\s*by\b/.test(p.s.slice(p.i))){return{kind:"tactic",raw:balanced(p)};}
  if(p.s[p.i]==="("){p.i++;const q=proof(p);token(p,")");return q;}
  const start=p.i,name=word(p);if(name!=="allStates_node_intro")return{kind:"ref",name};
  for(let j=0;j<4;j++)token(p,"_");
  const end=p.i,hp=proof(p),left=proof(p),right=proof(p);return{kind:"node",start,end,hp,left,right};
 }
 const trees=new Map();
 for(const m of old.matchAll(/^(?:private )?def ([A-Za-z_][A-Za-z0-9_]*) : StateTree :=\s*/gm)){const p={s:old,i:m.index+m[0].length};trees.set(m[1],tree(p));}
 const proofs=new Map();
 for(const m of old.matchAll(/^private theorem ([A-Za-z_][A-Za-z0-9_]*)\s*:\s*allStates (\(cellCheck [^\n]+\)) ([A-Za-z_][A-Za-z0-9_]*) = true := by\s+exact /gm)){const p={s:old,i:m.index+m[0].length};proofs.set(m[1],{name:m[1],predicate:m[2],tree:m[3],ast:proof(p)});}
 check("All2958 stored tree definitions parsed",trees.size===2958);
 check("All3969 original node proofs parsed",proofs.size===3969);
 const edits=new Map(J.source_stages[0].edits.map(e=>[e.start,e]));need(edits.size===11824,"No repeated edit positions");
 let nodes=0,children=0,empty=0,maxDepth=0;const seen=new Set();
 const norm=s=>s.replace(/\s+/g," ").trim();
 function resolve(t){const visited=new Set();while(t.kind==="ref"){need(!visited.has(t.name)&&trees.has(t.name),"Known acyclic tree ref");visited.add(t.name);t=trees.get(t.name);}return t;}
 function walk(p,t,predicate,owner,path,depth){
  maxDepth=Math.max(maxDepth,depth);
  if(p.kind==="ref"){const child=proofs.get(p.name);need(t.kind==="ref"&&child&&child.tree===t.name&&child.predicate===predicate,"Exact named child proof binding");children++;return;}
  const actual=resolve(t);
  if(actual.kind==="empty"){need(p.kind==="tactic"&&norm(p.raw)==="(by rfl)","Exact empty subtree proof");empty++;return;}
  need(actual.kind==="node"&&p.kind==="node","Actual node and proof shapes agree");
  const e=edits.get(p.start);need(e&&e.end===p.end&&e.owner===owner&&e.path===path,"Actual original application matches unique journal position");
  need(e.before==="allStates_node_intro _ _ _ _","Only original four arguments replaced");
  const expected="allStates_node_intro "+predicate+" "+actual.pivot+" "+actual.left.raw+" "+actual.right.raw;
  need(e.after===expected,"Explicit four arguments reconstructed from actual original StateTree");
  const hp="(by apply cellCheck_from_columns "+predicate.slice("(cellCheck ".length,-1)+" "+actual.pivot+" <;> decide)";
  need(p.hp.kind==="tactic"&&norm(p.hp.raw)===norm(hp),"Unchanged cell proof matches exact predicate and pivot");
  need(!seen.has(p.start),"Application once");seen.add(p.start);nodes++;
  walk(p.left,actual.left,predicate,owner,path+"L",depth+1);walk(p.right,actual.right,predicate,owner,path+"R",depth+1);
 }
 for(const q of proofs.values())walk(q.ast,{kind:"ref",name:q.tree},q.predicate,q.name,"",1);
 check("All11824 arguments independently reconstructed from original trees",nodes===11824&&seen.size===edits.size);
 check("All3958 named child links exact",children===3958);
 check("Finite proof bodies unchanged",nodes===11824,{node_proofs:nodes,empty_proofs:empty,local_max_proof_depth:maxDepth});
 check("No old four-placeholder applications remain",!selected.includes("allStates_node_intro _ _ _ _"));
 const rfl=J.source_stages[1].edits[0];check("Separate exact rfl only",rfl.before==="  rw [hp, hl, hr]\n"&&rfl.after===rfl.before+"  rfl\n");
 check("Exactly14 ordinary milestone checks",J.source_stages[2].edits.every(e=>e.before===""&&e.after==="\n#check "+e.marker+"\n")&&selected.split("\n").filter(x=>x.startsWith("#check ")).length===14);
 const controls=s=>s.split("\n").filter(l=>/^(?:import |set_option |#print axioms )/.test(l));
 check("Imports resources and axiom requests unchanged",JSON.stringify(controls(old))===JSON.stringify(controls(selected)));
 const pub=s=>[...s.matchAll(/^(?!private )(?:def|theorem|inductive|abbrev)\s+([A-Za-z_][A-Za-z0-9_]*)/gm)].map(x=>x[1]);
 check("Public declarations retained",JSON.stringify(pub(old))===JSON.stringify(pub(selected)),{count:pub(selected).length});
 check("Literal full0/12 theorem unchanged",old.includes(input.full_type.trim()+" := by")&&selected.includes(input.full_type.trim()+" := by")&&A.full_declaration===input.full_type.trim()&&A.explicit_arguments===0&&A.output_fields===12);
 check("Full imported audit unchanged",rawId(input.audit)==="578fa9114b94d5138772d69e517f255b5eddff7b"&&input.audit.includes("example :\n"+input.full_type.trim().split(" :\n")[1]+" := by\n  exact five_row_residual_finite_certificate"));
 check("Complete API before/after identities",rawId(J.api_stage.before)===J.api_stage.before_git_blob&&rawId(J.api_stage.after)===J.api_stage.after_git_blob&&J.api_stage.after===input.api);
 check("No holes or alternate evaluator",!/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(selected));
 check("Only existing compiled geometry imported",A.imported_source_binding.source_git_blob==="ea4012b96675e27403b6cdb61553cc9f2f7bcc42"&&controls(selected).filter(x=>x.startsWith("import ")).length===1);
 check("Unlocalized native failure remains qualified",A.original213_failure.module_exit_code===134&&A.original213_failure.declaration_location===null&&A.original213_failure.localized_cause===null&&A.structural_repair.compiler_fit==="UNTESTED");
 return{schema:"p196-root179-independent-fiverow-explicit-arguments-review-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks_passed:C.length,checks:C,structural:{trees:trees.size,proof_declarations:proofs.size,node_applications:nodes,named_child_bindings:children,empty_child_proofs:empty,local_max_proof_depth:maxDepth},native:0,new_candidate_enumerations:0};
}
