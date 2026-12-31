function reviewHighEighteen(I, manifest, H, S, P) {
  const rows=[], digest=new Map();
  const id=s=>{if(!digest.has(s))digest.set(s,H.ident(s));return digest.get(s);};
  const add=(name,ok)=>rows.push({name,ok:!!ok});
  const eq=(name,a,b)=>add(name,JSON.stringify(a)===JSON.stringify(b));
  const norm=s=>P.mask(s).replace(/exact @/g,"exact ").replace(/\s+/g," ").trim();
  const flat=s=>P.mask(s).replace(/\s+/g,"");
  const trim=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
  const identity=(label,body,expected)=>{const got=id(body);for(const k of ["bytes","sha256","git_blob"])eq(label+":"+k,got[k],expected[k]);};
  for(const x of manifest) {
    if(typeof I[x.role]!=="string")throw Error("Missing input "+x.role);
    identity("input:"+x.role,I[x.role],x.identity);
  }
  const complete=JSON.parse(I.AUTHOR_COMPLETE),receipt=JSON.parse(I.AUTHOR_RECEIPT);
  eq("author22",complete.members.length,22);eq("receipt22",receipt.members.length,22);
  eq("complete-receipt",id(I.AUTHOR_COMPLETE),receipt.complete);
  for(const x of complete.members) {
    identity("author-member:"+x.role,x.body,x.identity);
    eq("author-literal:"+x.role,x.body,I[x.role]);
    const r=receipt.members.find(r=>r.role===x.role);
    add("receipt-role:"+x.role,!!r);
    if(r)eq("receipt-identity:"+x.role,r.identity,x.identity);
  }
  const src=I.SOURCE,api=JSON.parse(I.API),inv=JSON.parse(I.INVERSE);
  const ds=S.scan(src).map(d=>({...d,body:trim(d.body),declaration:trim(d.declaration)}));
  const own=new Map(ds.map(d=>[d.name,d])),pubs=ds.filter(d=>!d.private),ns=ds[0].namespace;
  eq("namespace",ns,"Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit");
  eq("declarations",ds.length,21);eq("private",ds.filter(d=>d.private).length,14);
  eq("public",pubs.length,7);eq("public-args",pubs.reduce((n,d)=>n+d.arity,0),91);
  eq("public-defs",pubs.filter(d=>d.kind==="def").length,4);
  eq("imports",src.match(/^import .+$/gm),[
    "import P196.Direct196Nongrowth.TwoEntryDirectFlatHighTransport",
    "import P196.Direct196Nongrowth.TwoEntryTenEighteenDepartureExit"]);
  eq("options",src.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
  add("no-bypass",!/\b(?:sorry|admit|unsafe|native_decide|by_contra)\b|^axiom\s/m.test(P.mask(src)));
  add("no-new-global-binders",!/^variables?\b/m.test(P.mask(src)));
  for(const d of ds) {
    const a=api.declarations.find(x=>x.name===d.name);
    add("api-own:"+d.name,!!a);if(!a)continue;
    for(const k of ["name","qualified","namespace","private","kind","header","binders","type","args","arity","body","declaration","offset"])
      eq("api-own:"+d.name+":"+k,d[k],a[k]);
    eq("api-own-owner:"+d.name,a.owner,id(src).git_blob);
    eq("own-span:"+d.name,src.slice(d.offset,d.offset+d.declaration.length),d.declaration);
  }
  const audits={};
  for(const role of ["PUBLIC","FULL","PARENT_FULL","DONOR_FULL","PRE_FULL","INTERMEDIATE_FULL"])audits[role]=P.blocks(I[role]);
  const counts=a=>({queries:a.length,args:a.reduce((n,x)=>n+x.args.length,0),
    terminal_rfl:a.filter(x=>/exact (?:Iff\.rfl|rfl)\s*$/.test(x.proof)).length,
    recursive_rfl:a.filter(x=>/\b(?:Iff\.)?rfl\b/.test(P.mask(x.proof))&&!/exact (?:Iff\.rfl|rfl)\s*$/.test(x.proof)).length,
    constructor:a.filter(x=>x.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits"&&x.proof.startsWith("constructor")).length});
  eq("public-counts",counts(audits.PUBLIC),{queries:7,args:91,terminal_rfl:4,recursive_rfl:0,constructor:0});
  eq("full-counts",counts(audits.FULL),{queries:387,args:3613,terminal_rfl:212,recursive_rfl:5,constructor:1});
  eq("parent-counts",counts(audits.PARENT_FULL),{queries:366,args:3350,terminal_rfl:200,recursive_rfl:5,constructor:1});
  eq("donor-counts",counts(audits.DONOR_FULL),{queries:315,args:2656,terminal_rfl:169,recursive_rfl:5,constructor:1});
  const full=new Map(audits.FULL.map(a=>[a.query,a]));
  eq("full-unique",full.size,387);
  const expectedQueryList=audits.PARENT_FULL.map(a=>a.query).concat(audits.DONOR_FULL.filter(a=>!audits.PARENT_FULL.some(p=>p.query===a.query)).map(a=>a.query),pubs.map(d=>d.qualified));
  eq("full-exact-query-union",audits.FULL.map(a=>a.query),expectedQueryList);
  function contract(label,d,a) {
    add(label+":present",!!a);if(!a)return;
    eq(label+":binders",norm(a.binders),norm(d.binders));eq(label+":args",a.args,d.args);
    if(d.kind==="theorem"){
      eq(label+":type",norm(a.type),norm(d.type));
      eq(label+":application",norm(a.proof),norm("exact "+d.qualified+" "+d.args.join(" ")));
    }else{
      const relation=d.type==="Prop"?"↔":"=";
      eq(label+":full-body",norm(a.type),norm(d.qualified+" "+d.args.join(" ")+" "+relation+" ("+d.body+")"));
      eq(label+":rfl",norm(a.proof),relation==="↔"?"exact Iff.rfl":"exact rfl");
    }
  }
  for(let k=0;k<pubs.length;k++) {
    const d=pubs[k];
    eq("public-order:"+k,audits.PUBLIC[k].query,d.qualified);
    contract("public:"+d.name,d,audits.PUBLIC[k]);contract("full-own:"+d.name,d,full.get(d.qualified));
    for(const r of ["PUBLIC","FULL"])add("own-open:"+r+":"+d.name,audits[r].find(a=>a.query===d.qualified).opens.includes(ns));
  }
  for(let k=0;k<audits.PARENT_FULL.length;k++) {
    const a=audits.PARENT_FULL[k],b=audits.FULL[k];
    eq("parent-query:"+k,b.query,a.query);eq("parent-block:"+k,b.block,a.block);
  }
  let shared=0,added=0;
  for(let k=0;k<audits.DONOR_FULL.length;k++) {
    const a=audits.DONOR_FULL[k],b=full.get(a.query),isShared=audits.PARENT_FULL.some(p=>p.query===a.query);
    add("donor-query:"+k,!!b);
    if(b){eq("donor-binders:"+k,norm(b.binders),norm(a.binders));eq("donor-type:"+k,norm(b.type),norm(a.type));eq("donor-proof:"+k,norm(b.proof),norm(a.proof));}
    if(isShared)shared++;else{added++;if(b)eq("donor-added-literal:"+k,b.block,a.block);}
  }
  eq("donor-shared301",shared,301);eq("donor-added14",added,14);
  for(const r of ["PRE_FULL","INTERMEDIATE_FULL"]){
    eq("history-queries:"+r,audits[r].map(a=>a.query),audits.FULL.map(a=>a.query));
    for(let k=0;k<audits.FULL.length;k++)eq("history-assertion-literal:"+r+":"+k,audits[r][k].block,audits.FULL[k].block);
  }
  const ownerBodies={};
  for(const [role,b]of Object.entries(I))if(role.startsWith("OWNER_"))ownerBodies[role.slice(6)]=b;
  eq("used-contract-count",api.used_contracts.length,38);
  for(const a of api.used_contracts){
    const body=ownerBodies[a.owner];add("used-owner-present:"+a.qualified,typeof body==="string");
    if(typeof body!=="string")continue;
    identity("used-owner:"+a.qualified,body,a.identity);
    eq("used-owner-span:"+a.qualified,body.slice(a.offset,a.offset+a.declaration.length),a.declaration);
    const d=S.scan("namespace "+a.namespace+"\n"+a.declaration+"\nend "+a.namespace+"\n")[0];
    for(const k of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration"])eq("used-contract:"+a.qualified+":"+k,d[k],a[k]);
    contract("used-full:"+a.qualified,d,full.get(a.qualified));
    add("used-audit-namespace:"+a.qualified,full.get(a.qualified)?.opens.includes(a.namespace));
  }
  const carry=api.primitive_carry,foundation=ownerBodies[carry.source.git_blob];
  eq("carry-owner-namespace",carry.declared_namespace,"DecimalDigits");
  eq("carry-actual-span",foundation.slice(carry.offset_utf16,carry.end_utf16),carry.body);
  identity("carry-declaration-identity",carry.body,carry.identity);
  const carryAudit=full.get("DecimalDigits.carry");
  eq("carry-audit-owner",carryAudit.query,"DecimalDigits.carry");
  add("carry-body-not-folded-owner",!carryAudit.block.includes("FoldedDecimal.carry"));
  add("carry-recursion-whole",carryAudit.type.includes("| i + 1 => (q i + DecimalDigits.carry q i) / 10"));
  eq("literal-copy-count",api.copied_private.length,10);
  for(const c of api.copied_private){
    const body=ownerBodies[c.source.git_blob],d=own.get(c.name);
    const donor=S.scan(body).find(x=>x.name===c.name);
    eq("copy-current:"+c.name,d.declaration,c.declaration);
    eq("copy-donor:"+c.name,trim(donor.declaration),c.declaration);
    identity("copy-piece:"+c.name,c.declaration,c.identity);
  }
  const adapted=api.adapted_private;
  const donor=trim(S.scan(I.DONOR_SOURCE).find(d=>d.name===adapted.from).declaration);
  eq("adapter-donor",adapted.before,donor);
  let forward=donor;
  for(let k=0;k<adapted.spans.length;k++) {
    const x=adapted.spans[k];eq("adapter-single-forward:"+k,forward.split(x.before).length-1,1);
    forward=forward.replace(x.before,x.after);
  }
  eq("adapter-5-spans",adapted.spans.length,5);eq("adapter-current",forward,own.get(adapted.name).declaration);
  eq("adapter-api-after",adapted.after,forward);
  let reverse=forward;
  for(let k=adapted.spans.length-1;k>=0;k--){const x=adapted.spans[k];eq("adapter-single-reverse:"+k,reverse.split(x.after).length-1,1);reverse=reverse.replace(x.after,x.before);}
  eq("adapter-reverse",reverse,donor);
  let built=inv.source.prefix;
  eq("source-construction-pieces",inv.source.pieces.length,21);
  for(const p of inv.source.pieces){
    let text;
    if(p.mode==="literal_owner_declaration")text=trim(S.scan(ownerBodies[p.owner]).find(x=>x.name===p.donor_name).declaration);
    else if(p.mode==="exact_five_span_adapter")text=forward;
    else text=p.declaration;
    eq("construction-own:"+p.name,text,own.get(p.name).declaration);identity("construction-piece:"+p.name,text,p.identity);
    built+=text+p.gap_after;
  }
  eq("source-complete-construction",built,src);eq("source-additive-only",inv.no_source_replacement,true);
  eq("source-inverse-no-ref",inv.no_ref_action,true);

  for(const pair of [["high_ten_to_existing_exit_with_eighteen","high_ten_to_existing_exit"],["direct_flat_high_to_existing_exit_with_eighteen","direct_flat_high_to_existing_exit"]]){
    const d=own.get(pair[0]),old=S.scan(I.PARENT_SOURCE).find(x=>x.name===pair[1]);
    eq("adapter22:"+d.name,d.arity,22);eq("adapter-binders:"+d.name,d.binders,old.binders);eq("adapter-args:"+d.name,d.args,old.args);
    add("adapter-whole-parent-first:"+d.name,flat(d.type).startsWith("("+flat(old.type)+")∧"));
    eq("adapter-single-parent-call:"+d.name,(d.body.match(new RegExp("\\b"+old.name+"\\b","g"))||[]).length,1);
    add("adapter-ordered-call:"+d.name,norm(d.body).includes(norm(old.name+" "+old.args.join(" "))));
    add("adapter-retained-constructor:"+d.name,d.body.includes("⟨retained,"));
  }
  const main=own.get("high_eighteen_departure_to_existing_exit"),restrict=own.get("HighEighteenDepartureRestriction"),local=own.get("HighEighteenDepartureExitData");
  eq("supplied19",main.arity,19);
  add("supplied-parent-first",flat(main.type).startsWith("HighDirectFlatExitDataWPqhpguvij∧"));
  add("local-old-exit-first",flat(local.body).startsWith("EighteenDepartureExitDataWPqhpgs∧"));
  add("restriction-same-count",restrict.body.includes("∀ count, 0 < count → i + 2 * count ≤ j →"));
  add("restriction-whole-walk",restrict.body.includes("HighDirectFlatWalk W P q h p g u v i j count"));
  add("restriction-exact-j",restrict.body.includes("j = i + 2 * count + 1"));
  add("restriction-no-replacement",!restrict.body.includes("∃")&&!main.body.includes("Exists.choose"));
  const sequence=[
    "let s := i + 2 * count","have sroom : s < W","have lastStep := walk (count - 1)",
    "have middleIndex","have currentIndex","have departure := high_middle_eighteen_departure",
    "have gNine","have interior : s < j","have nextRoom : s + 1 < W",
    "have following := eighteen_departure_following","have nextCells := physical_cells",
    "have gZero","have exactExit","have currentUV","have followingV","have complete"];
  let previous=-1;
  for(const anchor of sequence){const p=main.body.indexOf(anchor);add("proof-order:"+anchor,p>=0&&p>previous);previous=p;}
  eq("same-walk-called-once",(main.body.match(/walk \(count - 1\)/g)||[]).length,1);
  add("positive-count-index-join",main.body.includes("i + 2 * (count - 1) + 1 = s - 1")&&main.body.includes("i + 2 * (count - 1) + 2 = s"));
  add("old-exit-contradicts-g9",main.body.includes("g j ≤ 4 := exited.1.1.1"));
  add("same-before-contradicts-g0",main.body.includes("before (s + 1) (by dsimp [s]; omega) earlier"));
  add("uv-from-current-cells",main.body.includes("currentCells.2.2.1"));
  add("next-v-from-next-cells",main.body.includes("nextCells.2.2.1.2.1"));
  add("actual-next-reflected-substitution",main.body.includes("rw [vInner] at followingV"));
  add("all-local-data-retained",main.body.includes("⟨following, savedMiddle, savedCurrentCells, nextCells, currentData, nextV⟩"));
  const scalar=own.get("high_uv_eighteen_cells");
  add("scalar-actual-inlets",scalar.header.includes("Cell U V 1 M ul ui")&&scalar.header.includes("Cell V 18 1 N vl vi"));
  add("v-not-nine-before-u-inverse",scalar.body.indexOf("have vNotNine")<scalar.body.indexOf("have uOut"));
  for(const part of [
    "TrueUVAt W u v q s","carry u s = 1 ∧ carry v s = 1",
    "carry u (s + 1) ≤ 1 ∧ carry v (s + 1) ≤ 1",
    "carry u (W - s) = carry u (s + 1)","carry v (W - s) = carry v (s + 1)",
    "v s = 8 + 10 * carry v (s + 1)","u s = 3 + 10 * carry u (s + 1) + 5 * carry v (s + 1)",
    "carry u (W - (s + 1)) = 1 ∧ carry v (W - (s + 1)) = 1"])
      add("true-uv:"+part,own.get("HighEighteenUVAt").body.includes(part));
  const vn=own.get("HighEighteenFollowingVAt").body;
  for(const part of [
    "q (s + 1) = 0","v (s + 1) + carry v (s + 1) = 10","carry v (s + 2) = 1",
    "carry v (W - (s + 2)) = carry v (s + 1)","q (s + 1) = 9",
    "v (s + 1) = 9 ∧ carry v (s + 1) = 0","carry v (s + 2) = 0 ∧ carry v (W - (s + 2)) = 1",
    "v (s + 1) = 14 ∧ carry v (s + 2) = 1","carry v (W - (s + 2)) + carry v (s + 1) = 1"])
      add("following-profile:"+part,vn.includes(part));
  add("no-old-uv-phase-cast",!main.body.includes("TenPhaseMiddleAt")&&!main.body.includes("TenCarryPhaseAt"));
  add("no-extra-return-predicate",!ds.some(d=>/\b(?:FirstGReturn|PostReturn)\b/.test(d.header)));
  const amendment=JSON.parse(I.AUDIT_AMENDMENT);
  for(const [label,list,prefix] of [["original",amendment.changes,"PRE_"],["intermediate",amendment.intermediate_changes,"INTERMEDIATE_"]]){
    for(const change of list){
      let f=I[prefix+change.role],b=I[change.role];
      identity(label+"-pre:"+change.role,f,change.before);
      for(const span of change.spans){
        eq(label+"-forward-bound:"+change.role,f.slice(span.offset_utf16,span.offset_utf16+span.before.length),span.before);
        f=f.slice(0,span.offset_utf16)+span.after+f.slice(span.offset_utf16+span.before.length);
      }
      eq(label+"-forward:"+change.role,f,I[change.role]);
      for(const span of [...change.spans].reverse()){
        eq(label+"-reverse-bound:"+change.role,b.slice(span.offset_utf16,span.offset_utf16+span.after.length),span.after);
        b=b.slice(0,span.offset_utf16)+span.before+b.slice(span.offset_utf16+span.after.length);
      }
      eq(label+"-reverse:"+change.role,b,I[prefix+change.role]);
    }
  }
  eq("correction-no-source-change",amendment.candidate_source_changes,0);
  eq("correction-no-assertion-change",amendment.assertion_changes,0);
  eq("correction-no-compiler-event",amendment.compiler_event,false);
  const marker="/- Exact missing Q9/Q18 donor contracts. -/";
  const p=I.FULL.indexOf(marker)+marker.length,e=I.FULL.indexOf("example ",p);
  const commands=I.FULL.slice(p,e).trim().split("\n").map(s=>s.trim()).filter(Boolean);
  const expected=[...new Set([...I.DONOR_FULL.slice(0,audits.DONOR_FULL[301].offset).matchAll(/^open .+$/gm)].map(m=>m[0]))];
  eq("corrected-donor95-commands",commands.length,95);eq("corrected-donor-complete-lines",commands,expected);
  for(let k=0;k<commands.length;k++)add("corrected-command:"+k,/^open (?:[A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*)(?:\s+\([A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*\))?$/.test(commands[k]));
  add("selective-open-not-fragmented",commands.includes("open Actual196FourteenSourceNineReturnSlice (growing_actual_interior_balance)")&&!commands.some(s=>s==="open (growing_actual_interior_balance)"));
  const original=JSON.parse(I.ORIGINAL_REPORT),intermediate=JSON.parse(I.INTERMEDIATE_REPORT),author=JSON.parse(I.REPORT);
  eq("original-checks-preserved",[original.checks,original.passed,original.failed],[1450,1435,15]);
  eq("intermediate-checks-preserved",[intermediate.checks,intermediate.passed,intermediate.failed],[1496,1495,1]);
  eq("author-selected-checks",[author.checks,author.passed,author.failed],[1505,1505,0]);
  const reproduction=JSON.parse(I.AUTHOR_REPRODUCTION_OBSERVED);
  eq("observed-reproduction-exact",reproduction.byte_exact,true);
  eq("observed-reproduction-counts",[reproduction.checks,reproduction.passed,reproduction.failed],[1505,1505,0]);
  eq("observed-reproduction-checker",reproduction.checker,id(I.CHECKER));
  eq("observed-reproduction-manifest",reproduction.inputs,id(I.INPUT_MANIFEST));
  eq("observed-reproduction-report",reproduction.report,id(I.REPORT));
  for(const [role,field] of [["PARENT_COMPLETE","members"],["PARENT_PEER_COMPLETE","records"],["DONOR_COMPLETE","records"],["DONOR_PEER_COMPLETE","members"]]){
    const c=JSON.parse(I[role]);
    for(const record of c[field])identity("dependency-member:"+role+":"+record.path,record.body,record.identity);
  }
  for(const [d,c,r]of [["PARENT_PEER_DECISION","PARENT_PEER_COMPLETE","PARENT_PEER_RECEIPT"],["DONOR_PEER_DECISION","DONOR_PEER_COMPLETE","DONOR_PEER_RECEIPT"]]){
    const decision=JSON.parse(I[d]),rec=JSON.parse(I[r]);
    add("dependency-uncompiled:"+d,JSON.stringify(decision).includes("UNCOMPILED"));
    eq("dependency-native0:"+d,decision.execution.native,0);
    eq("dependency-receipt-complete:"+r,rec.complete,id(I[c]));
    add("dependency-decision-held:"+d,I[c].includes(id(I[d]).git_blob));
  }
  const early=JSON.parse(I.EARLY_MATH);
  eq("early-source-unchanged",early.source,id(src));eq("early40",early.topic_count,40);
  for(const t of early.topics)add("math-anchor:"+t.id,src.includes(t.source_anchor));
  eq("early-no-concrete-source-defect",early.candidate_source_defects,[]);
  const failures=rows.filter(x=>!x.ok);
  return {schema:"p196.independent.high-u-q18.source-data-report.v1",
    status:failures.length?"REVIEW_CHECK_MISMATCH":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",
    selected_source:id(src),selected_public:id(I.PUBLIC),selected_full:id(I.FULL),
    checks:rows.length,passed:rows.length-failures.length,failed:failures.length,failures,rows,
    counts:{public:[7,91,4],full_assertions:387,full_arguments:3613,
      author_terminal_rfl_subset:212,recursive_body_assertions:5,constructor_body_assertions:1,
      complete_body_assertions:218,own_declarations:21,private:14,used_contracts:38,copied_private:10,adapted_private:1,
      author_members:22,author_inputs:47,mathematical_topics:40},
    qualification:"Bounded independent source, complete-contract, custody and audit comparisons. The 212 body convention counts terminal exact-rfl proofs only; all218 complete body assertions remain present. No Lean parser, elaboration, kernel, native, occurrence or whole-cone readiness claim.",
    execution:{javascript_source_data:1,lean_parser:0,lean_elaboration:0,native:0,host:0,provider:0,ref:0,branch:0,enumeration:0}};
}
return reviewHighEighteen;
