return function verifyCarryOwner(I){
 const R=I.records,H=Function(R.hash_helper.body)(),P=Function(R.parser.body)(),checks=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
 const serial=x=>JSON.stringify(x,null,2)+"\n";
 const norm=s=>P.mask(s).replace(/\s+/g," ").trim();
 function audits(s){
  const out=[],qs=[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
  for(const m of s.matchAll(/^example\b/gm)){
   const rest=s.slice(m.index+7),end=/^(?:example\b|#print\b|open\b|set_option\b|namespace\b|end\b|import\b)/m.exec(rest),block=rest.slice(0,end?end.index:rest.length).trim(),marks=[...block.matchAll(/:=\s*by\b/g)],mark=marks[marks.length-1];
   if(!mark)throw Error("Missing complete assertion boundary");
   const header=block.slice(0,mark.index).trim(),colon=P.top(header,":"),binders=header.slice(0,colon).trim();
   out.push({binders,args:P.args(binders),type:header.slice(colon+1).trim(),proof:block.slice(mark.index+mark[0].length).trim(),query:qs[out.length]});
  }
  if(qs.length!==out.length)throw Error("Query/assertion mismatch");
  return out;
 }
 const bodyAudit=x=>{const p=norm(x.proof);return p==="exact Iff.rfl"||p==="exact rfl"||p.startsWith("constructor ")||/^funext\b[\s\S]*rfl$/.test(p);};
 const counts=a=>[a.length,a.reduce((n,x)=>n+x.args.length,0),a.filter(bodyAudit).length];
 const applySpans=(text,spans,back=false)=>{
  let out=text;
  for(const p of [...spans].sort((a,b)=>b.offset-a.offset)){
   const from=back?p.after:p.before,to=back?p.before:p.after;
   if(out.slice(p.offset,p.offset+from.length)!==from)throw Error("Span mismatch");
   out=out.slice(0,p.offset)+to+out.slice(p.offset+from.length);
  }
  return out;
 };
 function editJson(text,ops,back=false){
  const value=JSON.parse(text);
  for(const op of back?[...ops].reverse():ops){
   let owner=value;for(const key of op.path.slice(0,-1))owner=owner[key];
   const key=op.path[op.path.length-1],from=back?op.after:op.before,to=back?op.before:op.after;
   if(!same(owner[key],from))throw Error("JSON path mismatch");
   owner[key]=to;
  }
  return serial(value);
 }
 for(const [name,r] of Object.entries(R))check("whole_identity:"+name,same(H.ident(r.body),r.identity));
 const inv=JSON.parse(R.inverse.body),sel=JSON.parse(R.selection.body);
 check("scope:no_source_changes",same(inv.source_changes,[]));
 check("scope:no_public_audit_changes",same(inv.public_audit_changes,[]));
 check("scope:two_audits_four_tokens",inv.audit_patches.length===2&&inv.audit_patches.every(x=>x.spans.length===2));
 const expectedCounts={g3:[201,1500,109],mixed:[213,1593,117]};
 const carryType="DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)";
 for(const p of inv.audit_patches){
  const old=R[p.kind+"_before"],cur=R[p.kind+"_after"];
  check(p.kind+":before_identity",same(old.identity,p.before));
  check(p.kind+":after_identity",same(cur.identity,p.after));
  check(p.kind+":forward_whole_bytes",applySpans(old.body,p.spans)===cur.body);
  check(p.kind+":inverse_whole_bytes",applySpans(cur.body,p.spans,true)===old.body);
  check(p.kind+":exact_token_pairs",p.spans.every(x=>x.before==="FoldedDecimal.carry"&&x.after==="DecimalDigits.carry"));
  check(p.kind+":whole_identifier_boundaries",p.spans.every(x=>!/[A-Za-z0-9_'.]/.test(old.body[x.offset-1]||"")&&!/[A-Za-z0-9_'.]/.test(old.body[x.offset+x.before.length]||"")));
  check(p.kind+":only_two_old_qualified_names",(old.body.match(/\bFoldedDecimal\.carry\b/g)||[]).length===2);
  check(p.kind+":no_old_owner_remains",!/\bFoldedDecimal\.carry\b/.test(cur.body));
  const a=audits(old.body),b=audits(cur.body),changed=a.map((x,i)=>same(x,b[i])?null:i).filter(x=>x!==null);
  check(p.kind+":before_counts",same(counts(a),expectedCounts[p.kind]),counts(a));
  check(p.kind+":after_counts",same(counts(b),expectedCounts[p.kind]),counts(b));
  check(p.kind+":one_assertion_changed",changed.length===1,changed);
  check(p.kind+":queries_literal",same(a.map(x=>x.query),b.map(x=>x.query)));
  check(p.kind+":all_binders_and_arguments_literal",same(a.map(x=>[x.binders,x.args]),b.map(x=>[x.binders,x.args])));
  check(p.kind+":all_proofs_literal",same(a.map(x=>x.proof),b.map(x=>x.proof)));
  check(p.kind+":changed_assertion_is_carry",changed.length===1&&b[changed[0]].query==="DecimalDigits.carry");
  const c=b.find(x=>x.query==="DecimalDigits.carry");
  check(p.kind+":complete_recursive_equation",norm(c.type)===carryType);
  check(p.kind+":recursive_proof_literal",norm(c.proof)==="funext n cases n <;> rfl");
  check(p.kind+":carry_only_one_parameter",same(c.args,["q"]));
  check(p.kind+":unchanged_other_assertions",a.every((x,i)=>changed.includes(i)||same(x,b[i])));
 }
 check("binding:exact_four_records",same(inv.binding_patches.map(x=>x.label),["G3_API","MIXED_API","MIXED_DEPENDENCY","MIXED_PREMISES"]));
 const expectedPaths={G3_API:["audit_selection.full","audit_selection.classification"],MIXED_API:["audit_selection.full","audit_selection.inherited"],MIXED_DEPENDENCY:["audit.full","audit.inherited"],MIXED_PREMISES:["parent_audit"]};
 for(const p of inv.binding_patches){
  const a=R[p.label+"_before"],b=R[p.label+"_after"];
  check(p.label+":before_identity",same(a.identity,p.before));
  check(p.label+":after_identity",same(b.identity,p.after));
  check(p.label+":before_serialization",serial(JSON.parse(a.body))===a.body);
  check(p.label+":after_serialization",serial(JSON.parse(b.body))===b.body);
  check(p.label+":only_authorized_paths",same(p.changes.map(x=>x.path.join(".")),expectedPaths[p.label]));
  check(p.label+":whole_forward_bytes",editJson(a.body,p.changes)===b.body);
  check(p.label+":whole_inverse_bytes",editJson(b.body,p.changes,true)===a.body);
  if(p.label.endsWith("API")){
   const aa=JSON.parse(a.body),bb=JSON.parse(b.body);delete aa.audit_selection;delete bb.audit_selection;
   check(p.label+":all_mathematical_API_fields_literal",same(aa,bb));
  }
 }
 const expectedSources={
  g3_core:"e70b94efd6672fa9068bad0f5cc651fd6ba57f0a",
  g3_actual:"752056228876c5b52ebdfb233f180fbf321734f8",
  mixed_core:"03f040df1cae2d69c3e3651199611d8b32353c48",
  mixed_actual:"cf4e780339969309fe20ddbe4644bbba28a2f199"
 };
 for(const [k,v] of Object.entries(expectedSources))check("source_unchanged:"+k,R[k].identity.git_blob===v&&sel.sources_unchanged.some(x=>same(x.identity,R[k].identity)));
 check("g3_public:literal",R.g3_public.identity.git_blob==="b558ed40f5839f4b01297c65c9e1b445e9ee23d8"&&same(sel.public_audits_unchanged.g3,R.g3_public.identity));
 check("mixed_public:literal",R.mixed_public.identity.git_blob==="d9f44d36b20ae6c12be405b6688e6f059f6974f0"&&same(sel.public_audits_unchanged.mixed,R.mixed_public.identity));
 const owner=sel.owner,foundation=R.foundation.body;
 check("owner:exact_foundation",R.foundation.identity.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&owner.source===R.foundation.identity.git_blob);
 check("owner:exact_recursive_declaration",foundation.slice(owner.source_offset,owner.source_offset+owner.declaration.length)===owner.declaration);
 check("owner:qualified_name",owner.qualified==="DecimalDigits.carry");
 const before=foundation.slice(0,owner.source_offset),open=before.lastIndexOf("namespace DecimalDigits"),end=before.lastIndexOf("end DecimalDigits");
 check("owner:declared_namespace",open>=0&&open>end);
 check("owner:exact_equation_rhs",owner.declaration==="def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10");
 check("inheritance:whole_corrected_g3_literal",R.mixed_after.body.includes(R.g3_after.body));
 check("inheritance:whole_old_g3_literal",R.mixed_before.body.includes(R.g3_before.body));
 const gen=Function(R.generator.body)(),built=gen(P,R.mixed_core.body,R.mixed_actual.body,R.g3_after.body);
 check("generator:exact_original_identity",R.generator.identity.git_blob==="d6b1b029c632f3a79f049184f951bf7dbc5e5a12");
 check("generator:mixed_full_exact",built.full===R.mixed_after.body);
 check("generator:mixed_public_literal",built.public===R.mixed_public.body);
 const sg=JSON.parse(R.G3_API_after.body).audit_selection,sm=JSON.parse(R.MIXED_API_after.body).audit_selection,dep=JSON.parse(R.MIXED_DEPENDENCY_after.body),prem=JSON.parse(R.MIXED_PREMISES_after.body);
 check("join:g3_API_full",same(sg.full,R.g3_after.identity));
 check("join:mixed_API_full",same(sm.full,R.mixed_after.identity));
 check("join:mixed_API_parent",same(sm.inherited,R.g3_after.identity));
 check("join:dependency_full",same(dep.audit.full,R.mixed_after.identity));
 check("join:dependency_parent",same(dep.audit.inherited,R.g3_after.identity));
 check("join:premise_parent",same(prem.parent_audit,R.g3_after.identity));
 check("history:prior_source_and_audit_records_retained",!!sel.history.g3_namespace_peer_complete&&!!sel.history.mixed_previous_complete&&!!sel.history.qualification);
 check("status:no_native_or_math_change",sel.no_native_event===true&&sel.no_source_or_mathematical_change===true&&inv.native===0);
 return {schema:"p196.g3-mixed.carry-owner-checks.v1",status:checks.every(x=>x.pass)?"PASS_DATA_SOURCE_ONLY":"FAIL",executed:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,counts:expectedCounts,source_changes:0,public_audit_changes:0,changed_assertions:2,changed_qualified_references:4,native:0};
};
