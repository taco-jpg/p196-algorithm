"use strict";
return function check(I) {
  const req=k=>{if(typeof I[k]!=="string")throw Error("Missing exact input "+k);return I[k];};
  const obj=k=>JSON.parse(req(k)), helpers=obj("HELPERS");
  const H=Function(helpers.H)();
  const E=Function(helpers.E+";return {apiDecl,binderArgs};")();
  const R=Function(helpers.R+";return {maskLeanPreservingLength};")();
  const P=Function(req("PARSER"))();
  const records=[];
  const same=(id,actual,expected)=>{const pass=JSON.stringify(actual)===JSON.stringify(expected);records.push(pass?{id,pass}:{id,pass,actual,expected});};
  const yes=(id,actual)=>same(id,Boolean(actual),true);
  const clean=x=>typeof x==="string"?x.slice(0,R.maskLeanPreservingLength(x).trimEnd().length).trimEnd():x;
  const compact=x=>x.replace(/\s+/g," ").trim();
  const must=(xs,p,label)=>{const found=xs.filter(p);if(found.length!==1)throw Error("Expected one "+label+"; got "+found.length);return found[0];};
  const manifest=obj("INPUTS");
  for(const item of manifest.inputs){const body=req(item.role),actual=H.ident(body);for(const field of["bytes","sha256","git_blob"])same("identity."+item.role+"."+field,actual[field],item.identity[field]);}
  const source=req("SOURCE"),api=obj("API"),parent=obj("PARENT_API");
  const own=api.declarations,used=api.used_contracts;
  const key=d=>d.owner+":"+d.qualified;
  const parentContracts=[...parent.used_contracts,...parent.declarations];
  same("api.own.count",own.length,10);
  same("api.parent.complete.count",parentContracts.length,220);
  same("api.imported.count",used.length,231);
  same("api.new.imported.count",api.new_used_contracts.length,11);
  same("api.total.count",own.length+used.length,241);
  same("api.contract.keys.unique",new Set([...own,...used].map(key)).size,241);
  same("api.count.label",api.counts.total_complete_declarations,241);
  const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner"];
  for(const d of own){
    const actual=E.apiDecl(source,d.name,H.ident(source).git_blob);
    for(const field of fields)same("own."+d.name+"."+field,(field==="body"||field==="declaration")?clean(actual[field]):actual[field],d[field]);
  }
  for(const d of parentContracts){
    const current=must(used,x=>key(x)===key(d),key(d));
    for(const field of fields)same("inherited."+d.qualified+"."+field,current[field],d[field]);
  }
  for(const item of api.defining_source_comparisons){
    const d=must(used,x=>x.owner===item.owner&&x.qualified===item.qualified,item.qualified);
    const actual=E.apiDecl(req(item.role),item.name,item.owner);
    for(const field of fields)same("owner."+item.qualified+"."+field,(field==="body"||field==="declaration")?clean(actual[field]):actual[field],d[field]);
  }
  same("owner.direct.comparisons",api.defining_source_comparisons.length,32);
  for(const d of api.new_used_contracts){
    const current=must(used,x=>key(x)===key(d),key(d));
    for(const field of fields)same("newImported."+d.qualified+"."+field,current[field],d[field]);
    yes("newImported."+d.qualified+".hasWholeOwner",api.defining_source_comparisons.some(x=>x.owner===d.owner&&x.qualified===d.qualified));
  }
  const pb=P.blocks(req("PUBLIC")),fb=P.blocks(req("FULL")),old=P.blocks(req("PARENT_FULL"));
  same("public.blocks",pb.length,10);
  same("public.args",pb.reduce((n,b)=>n+b.args.length,0),152);
  same("public.body",pb.filter(b=>b.proof==="exact Iff.rfl"||b.proof==="exact rfl").length,4);
  same("full.blocks",fb.length,559);
  same("full.args",fb.reduce((n,b)=>n+b.args.length,0),5958);
  same("full.parent.blocks",old.length,549);
  same("full.unique.queries",new Set(fb.map(b=>b.query)).size,559);
  const terminal=fb.filter(b=>b.proof==="exact Iff.rfl"||b.proof==="exact rfl");
  const recursive=fb.filter(b=>b.proof.startsWith("funext "));
  const constructor=fb.filter(b=>b.proof.startsWith("constructor"));
  same("full.terminal.rfl",terminal.length,320);
  same("full.recursive",recursive.length,5);
  same("full.constructor",constructor.length,1);
  same("full.complete.bodies",terminal.length+recursive.length+constructor.length,326);
  for(let n=0;n<old.length;n++){
    same("full.parent."+n+".query",fb[n].query,old[n].query);
    same("full.parent."+n+".complete.block",fb[n].block,old[n].block);
  }
  for(let n=0;n<own.length;n++){
    const d=own[n],b=pb[n],q=fb[old.length+n];
    same("public."+d.name+".query",b.query,d.qualified);
    same("public."+d.name+".binders",b.binders,d.binders);
    same("public."+d.name+".args",b.args,d.args);
    const expected=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n  ("+d.body+")":d.type;
    same("public."+d.name+".type",b.type,expected);
    const proof=d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ");
    same("public."+d.name+".proof",b.proof,proof);
    same("full.new."+d.name+".block",q.block,b.block);
    yes("public."+d.name+".ownerOpen",b.opens.includes(d.namespace));
  }
  for(const d of api.new_used_contracts){
    const b=must(fb,x=>x.query===d.qualified,d.qualified+" audit");
    same("newAudit."+d.name+".binders",b.binders,d.binders);
    same("newAudit."+d.name+".args",b.args,d.args);
    if(d.kind==="def"){
      same("newAudit."+d.name+".proof",b.proof,"exact Iff.rfl");
      same("newAudit."+d.name+".complete.body",compact(b.type),compact(d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")"));
    }else{
      same("newAudit."+d.name+".complete.type",b.type,d.type);
    }
  }
  const generated=Function(req("GENERATOR"))()(I);
  same("generator.public",H.ident(generated.public),H.ident(req("PUBLIC")));
  same("generator.full",H.ident(generated.full),H.ident(req("FULL")));
  same("generator.public.whole",generated.public,req("PUBLIC"));
  same("generator.full.whole",generated.full,req("FULL"));
  const inverse=obj("INVERSE");
  const apply=(s,ops)=>{for(const op of ops){if(s.slice(op.offset,op.offset+op.remove.length)!==op.remove)throw Error("Span mismatch");s=s.slice(0,op.offset)+op.insert+s.slice(op.offset+op.remove.length);}return s;};
  const reverse=(s,ops)=>apply(s,[...ops].reverse().map(op=>({...op,remove:op.insert,insert:op.remove})));
  same("inverse.source.forward",apply(req("PARTIAL"),inverse.source.partial_to_selected),source);
  same("inverse.source.backward",reverse(source,inverse.source.partial_to_selected),req("PARTIAL"));
  same("inverse.audit.forward",apply(req("PARENT_FULL"),inverse.audit.operations),req("FULL"));
  same("inverse.audit.backward",reverse(req("FULL"),inverse.audit.operations),req("PARENT_FULL"));
  same("inverse.audit.operations",inverse.audit.operations.length,2);
  same("inverse.selected.source",inverse.source.selected,H.ident(source));
  same("inverse.parent.source",inverse.source.parent_source,H.ident(req("PARENT_SOURCE")));
  const get=n=>must([...own,...used],d=>d.name===n,n);
  const oldEndpoint=must(parent.declarations,d=>d.name==="seventeen_high_eighteen_outer_fourteen_prior_transport","parent endpoint");
  const endpoint=get("seventeen_high_eighteen_outer_fourteen_prior_cluster");
  same("original17.binders",endpoint.binders,oldEndpoint.binders);
  same("original17.arity",endpoint.arity,17);
  yes("original17.wholeParentFirst",endpoint.type.startsWith("("+oldEndpoint.type+") ∧"));
  const supply=obj("SUPPLY");
  same("supply.original17.binders",supply.original17.selected_binders,endpoint.binders);
  same("supply.original17.parentBinders",supply.original17.parent_binders,oldEndpoint.binders);
  same("supply.original17.parentType",supply.original17.parent_complete_conclusion,oldEndpoint.type);
  same("supply.original17.selectedType",supply.original17.selected_complete_conclusion,endpoint.type);
  same("supply.original17.inputsUnchanged",supply.no_new_original_inputs,true);
  for(const p of supply.predicates){const d=get(p.name);for(const f of["binders","type","body"])same("supply."+p.name+"."+f,p[f],d[f]);}
  same("supply.fiveTerminal",supply.terminal_guards,["q(s+1)=9","carry u(s+1)=0","carry v(s+1)=1","v(s+1)=14","carry r(s+1)=1"]);
  same("supply.fiveOuter",supply.outer_guards,["carry b s=1","carry a(s+1)=1","carry b(s+1)=1","carry a(s+2)=0","carry c(s-1)=0"]);
  same("supply.Q12",supply.conditional_guard,"q (s - 5) = 12");
  const selected=get("PriorTwelveSelectedAt"),selectedOwner=get("ResolvedHCountData");
  const alpha=selectedOwner.body.replace(/^∃ count,\s*/,"").replace(/\bcount\b/g,"selected").replace(/\bi\b/g,"(s - 6)");
  same("selected.complete.owner.alpha",compact(selected.body),compact(alpha));
  const sameEntry=get("prior_twelve_resolved_same_entry").body;
  const predicates=get("EighteenPriorTwelveSameEntryAt").body;
  for(const token of["have saved := old","have savedEntry := entry","have savedPrior := prior","rcases old.2 with ⟨selected, positive, bounded, walk, lastStep, outcome⟩","saved.1.1.2.1","walk, lastStep, outcome","path 1 = s - 6 + selected","HighDirectFlatUVTenAt"]){
    yes("sameEntry.retained."+token,sameEntry.includes(token)||predicates.includes(token));
  }
  for(const token of["selected = 1","count = 2","path 0 = s - 6","path 1 = s - 6 + selected","path count = s - 3","ClusterTrace","ClusterTerminalAt","H4TransportData","HighDirectFlatUVMiddleAt","s - 3 + 1 = i","¬ s - 3 + 1 < i"])
    yes("sameEntry.contract."+token,predicates.includes(token));
  for(const token of["have firstEdge : ClusterEdgeAt","have secondEdge : ClusterEdgeAt","let path : Nat → Nat","if n = 0 then s - 6 else if n = 1 then s - 5 else s - 3","have resolution : ClusterResolutionData","have cluster : ResolvedHClusterData","pathZero","pathOne","pathTwo"])
    yes("sameEntry.proof."+token,sameEntry.includes(token));
  same("consumer.parent.calls",(endpoint.body.match(/have retained := seventeen_high_eighteen_outer_fourteen_prior_transport/g)||[]).length,1);
  same("consumer.resolver.calls",(endpoint.body.match(/have resolved := reversed_h_exit_resolve_all/g)||[]).length,1);
  same("consumer.sameEntry.calls",(endpoint.body.match(/exact prior_twelve_resolved_same_entry/g)||[]).length,1);
  yes("consumer.roomBeforeResolver",endpoint.body.indexOf("have room : 3 + k < W")<endpoint.body.indexOf("have resolved := reversed_h_exit_resolve_all"));
  yes("consumer.existingRHExit",endpoint.body.includes("mapU mapV room reentered.2"));
  yes("consumer.existingHighCount",endpoint.body.includes("resolved sameExit (by omega)"));
  yes("consumer.noNewTraversal",!/\b(?:reversed_h_to_existing_exit|cluster_to_classified_terminal|high_direct_flat_to_existing_exit)\b/.test(source));
  const coverage=obj("COVERAGE");
  same("coverage.rows",coverage.constructor_rows.length,10);
  same("coverage.lowRows",coverage.constructor_rows.filter(x=>x.incompatible!==null).length,9);
  same("coverage.tuple",[coverage.tuple.Q,coverage.tuple.H,coverage.tuple.P,coverage.tuple.G],[9,9,9,0]);
  for(const row of coverage.low_contracts){
    const d=must(used,x=>x.owner===row.owner.git_blob&&x.qualified===row.contract.qualified,row.contract.qualified);
    for(const f of fields)same("coverage.owner."+d.qualified+"."+f,row.contract[f],d[f]);
  }
  yes("coverage.originalEntryObstruction",coverage.missing_global_guard.correlated_obstruction.includes("returnedHigh=(s−3)+1=i"));
  same("coverage.newOriginalInput",coverage.guard_coverage.no_new_original_input,true);
  same("history.sourceUnchanged",obj("HISTORY").source_changes_after_selected_publication,0);
  same("history.labels.R455",obj("HISTORY").count_labels.R455,{own:10,imported:231,total:241});
  same("argument.topicCount",obj("ARGUMENT").topics.length,34);
  for(const role of["API","SUPPLY","ARGUMENT"]){
    const d=obj(role);same("scope."+role+".native",d.execution.native,0);
    same("scope."+role+".host",d.execution.host,0);
    same("scope."+role+".ref",d.execution.ref,0);
  }
  const imports=[...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
  same("source.singleParentImport",imports,["P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorTransport"]);
  const masked=R.maskLeanPreservingLength(source);
  yes("source.noUnsafeOrUnavailableTokens",!/\b(?:sorry|admit|axiom|native_decide|by_contra)\b|\bNat\.find\b|\bMathlib\b/.test(masked));
  yes("source.autoImplicitFalse",source.includes("set_option autoImplicit false"));
  yes("source.asyncFalse",source.includes("set_option Elab.async false"));
  const failed=records.filter(x=>!x.pass);
  return{schema:"R455_SOURCE_DATA_CHECK_REPORT_V1",status:failed.length?"CHECK_FAILURE":"PASS_SOURCE_DATA_ONLY",selection:{source:H.ident(source),public:H.ident(req("PUBLIC")),full:H.ident(req("FULL")),api:H.ident(req("API"))},input_manifest:H.ident(req("INPUTS")),counts:{checks:records.length,passed:records.length-failed.length,failed:failed.length,own_contracts:10,imported_contracts:231,total_contracts:241,direct_owner_comparisons:32,inputs:manifest.inputs.length,topics:34,public:[10,152,4],full:[559,5958,326]},checks:records,failures:failed,execution:{javascript:"executed source/text/API/hash comparisons",lean_parser:0,lean_compiler:0,native:0,host:0,provider:0,ref:0,enumeration:0},scope:"Source/API/text evidence only. No Lean verification, native admission, actual196 realization, full cycle, global induction or whole-kappa1 exclusion."};
};