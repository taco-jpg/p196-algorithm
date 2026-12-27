function reconcilePrefix9Statements(handoff, comparison, oldScope, U) {
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const need=(p,m)=>{if(!p)throw Error(m);};
  const identity=raw=>U.rawIdentity(U.utf8Encode(raw,33554432));
  const normPin=p=>({bytes:p.bytes,computed_git_blob:p.computed_git_blob??p.git_blob,sha256:p.sha256});
  const compact=s=>s.replace(/\s+/g,"");
  const parseBinders=(text,prefix)=>{
    need(text.startsWith(prefix),"Header prefix "+prefix);
    let at=prefix.length;const args=[],groups=[];
    while(/\s/.test(text[at]??""))at++;
    while(text[at]==="("){
      let start=at,depth=0;
      do{if(text[at]==="(")depth++;if(text[at]===")")depth--;at++;need(at<=text.length,"Unclosed binder");}while(depth);
      const g=text.slice(start,at),inside=g.slice(1,-1),colon=inside.indexOf(":");
      need(colon>=0,"Untyped binder");
      const names=inside.slice(0,colon).trim().split(/\s+/),type=inside.slice(colon+1).trim();
      for(const name of names){need(/^[A-Za-z_][A-Za-z0-9_']*$/.test(name),"Unexpected binder "+name);args.push({name,type});}
      groups.push(g);while(/\s/.test(text[at]??""))at++;
    }
    return {arguments:args,groups,rest:text.slice(at),offset:at};
  };
  const rows=[],checks=[],seen=new Set(["P196.Foundations.LychrelDigitSums"]);
  const all=[...handoff.preexisting_context,...handoff.modules];
  need(all.length===10,"ten modules");
  for(let i=0;i<all.length;i++){
    const m=all[i],source=m.source.raw,audit=m.imported_audit.raw;
    need(eq(identity(source),normPin(m.source.pin)),"Source identity "+m.module);
    need(eq(identity(audit),normPin(m.imported_audit.pin)),"Audit identity "+m.module);
    const imports=[...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
    need(imports.length>0&&imports.every(x=>x==="Std"||seen.has(x)),"Closed import order "+m.module);
    if(m.literal_imports)need(eq(imports,m.literal_imports),"Handoff imports");
    const auditImports=[...audit.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
    need(eq(auditImports,[m.module]),"Audit sole import");
    const publicNames=[...source.matchAll(/^theorem (\S+?)(?:\s|$)/gm)].map(x=>x[1]);
    need(publicNames.length===m.endpoints.length,"No missing public theorem "+m.module);
    const sourcePrint=[...source.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
    const auditPrint=[...audit.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
    const exampleStarts=[...audit.matchAll(/^example(?:\s|$)/gm)].map(x=>x.index);
    need(exampleStarts.length===m.endpoints.length,"Full examples "+m.module);
    const statements=[];
    for(let j=0;j<m.endpoints.length;j++){
      const e=m.endpoints[j],qualified=e.qualified_name??e.name,short=qualified.split(".").pop(),header=e.header.trimEnd();
      need(publicNames[j]===short,"Public order");
      need(source.split(header+" := by").length===2,"Literal public declaration "+qualified);
      const parsed=parseBinders(header,"theorem "+short);
      need(parsed.rest.startsWith(":"),"Source result colon");
      const returned=parsed.rest.slice(1).trim();
      need(eq(parsed.arguments.map(x=>x.name),e.arguments)&&parsed.arguments.length===e.arity,"Complete source arguments "+qualified);
      need(compact(returned)===compact(e.return_type),"Complete source result "+qualified);
      const start=exampleStarts[j],end=audit.indexOf("#print axioms ",start);
      need(end>start,"Full audit query after example");
      const block=audit.slice(start,end).trimEnd();
      const markers=[...block.matchAll(/ := (?:by\b|@)/g)];
      need(markers.length===1,"Audit proof boundary "+qualified);
      const cut=markers[0].index,fullHeader=block.slice(0,cut),tail=block.slice(cut+4);
      const forall=fullHeader.startsWith("example : ∀");
      const pa=parseBinders(fullHeader,forall?"example : ∀":"example");
      need(pa.rest.startsWith(forall?",":":"),"Full audit result separator");
      need(eq(pa.arguments.map(x=>({name:x.name,type:compact(x.type)})),parsed.arguments.map(x=>({name:x.name,type:compact(x.type)}))),"Full audit binders/types "+qualified);
      need(compact(pa.rest.slice(1))===compact(returned),"Full audit result "+qualified);
      const call=forall?"@"+qualified:"exact "+qualified+" "+e.arguments.join(" ");
      need(tail.trim()===(forall?call:"by\n  "+call),"Exact full application "+qualified);
      need(auditPrint[j]===qualified,"Full audit axiom endpoint");
      need(sourcePrint[j]===qualified||sourcePrint[j]===short,"Source axiom endpoint");
      statements.push({endpoint:qualified,public_header:header,public_header_delimiter:" := by",
        full_header:fullHeader,header_delimiter:" :=",explicit_arguments:e.arity,
        argument_names:[...e.arguments],arguments:parsed.arguments,return_type:returned,
        full_call:call,full_block:block,audit_git_blob:m.imported_audit.pin.git_blob,
        full_type_form:forall?"EXPLICIT_FORALL_WHOLE_THEOREM":"EXPLICIT_LOCAL_BINDERS_FULL_APPLICATION"});
      checks.push({module:m.module,endpoint:qualified,arguments:e.arity,literal_public_header:true,complete_imported_type:true,full_application:true,full_type_form:statements.at(-1).full_type_form});
    }
    need(sourcePrint.length===statements.length&&auditPrint.length===statements.length,"Exact queries");
    const total=statements.reduce((s,x)=>s+x.explicit_arguments,0);
    const old=oldScope.targets.find(x=>x.module===m.module);
    if(i<5)need(old&&old.git_blob===m.source.pin.git_blob&&old.audit.git_blob===m.imported_audit.pin.git_blob,"Five context bodies literal");
    const num=String(i+1).padStart(2,"0"),rel=m.module.replace(/\./g,"/");
    rows.push({module:m.module,...m.source.pin,source:{path:"sources/"+rel+".lean",...m.source.pin},
      audit:{path:"audits/"+num+"/ImportedAudit.lean",...m.imported_audit.pin},
      context_source:rel+".lean",context_object:rel+".olean",context_audit:"ImportedAudits/PrefixNine"+num+".lean",
      imports,endpoints:statements.map(x=>x.endpoint),source_axiom_endpoints:statements.map(x=>x.endpoint),
      source_print_names:sourcePrint,source_axiom_query_status:"ALL_PUBLIC_ENDPOINTS_QUERIED",
      audit_axiom_endpoints:auditPrint,full_statements:statements,supplemental_statements:[],
      audit_examples:statements.length,audit_example_arities:statements.map(x=>x.explicit_arguments),
      primary_explicit_arguments:total,supplemental_explicit_arguments:0,audit_explicit_arguments:total,
      classification:"NEW_SOURCE",closure_role:i<5?"PREEXISTING_SOURCE_CURRENT_OBJECT_UNBOUND":"PREFIX_NINE_TARGET_SOURCE",
      source_native_acceptance:null,prior_native_attempts:0});
    seen.add(m.module);
  }
  need(eq(handoff.topological_import_order,["P196.Foundations.LychrelDigitSums",...rows.map(x=>x.module)]),"Complete handoff order");
  const old15=comparison.old_core.endpoints[2],new15=comparison.new_core.endpoints[2];
  need(new15.header===handoff.modules[4].endpoints[2].header,"Comparison new full15 body");
  const oldParsed=parseBinders(old15.header.trimEnd(),"theorem "+old15.name);
  const newParsed=parseBinders(new15.header.trimEnd(),"theorem "+new15.name);
  need(eq(oldParsed.arguments,newParsed.arguments)&&eq(old15.arguments,new15.arguments)&&old15.arity===15&&new15.arity===15,"Same full15 caller");
  need(compact(oldParsed.rest)===":cut<13"&&compact(newParsed.rest)===":cut<9","Strengthened result only");
  const context=rows.slice(0,5),target=rows.slice(5);
  need(context.reduce((s,x)=>s+x.endpoints.length,0)===17&&context.reduce((s,x)=>s+x.audit_explicit_arguments,0)===106,"Context17/106");
  need(target.reduce((s,x)=>s+x.endpoints.length,0)===10&&target.reduce((s,x)=>s+x.audit_explicit_arguments,0)===69,"Target10/69");
  return {schema:"p196-prefix9-statement-reconciliation-v1",status:"SOURCE_ONLY_LITERAL_FULL_TYPES_RECONCILED",rows,checks,
    full15:{old_endpoint:old15.qualified_name,new_endpoint:new15.qualified_name,old_header:old15.header,new_header:new15.header,
      exact_same_arguments:oldParsed.arguments,old_conclusion:"cut < 13",new_conclusion:"cut < 9",added_caller_premises:0},
    counts:{fresh_modules:10,full_endpoints:27,arguments:175,stages:30,native_originals:193},
    no_mathematical_source_edits:true,no_audit_edits:true,no_native_claim:true,
    comparison_qualification:comparison.logical_comparison,
    excluded:handoff.excluded_from_this_scope};
}