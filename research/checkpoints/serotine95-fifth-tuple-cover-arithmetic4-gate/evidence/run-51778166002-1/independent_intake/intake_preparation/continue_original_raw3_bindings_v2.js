
function raw3BinderNames(header) {
  const names=[];let at=0;
  while(at<header.length) {
    while(/\s/.test(header[at]||""))at++;
    if(header[at]!== "(")break;
    let level=1,end=at+1;for(;end<header.length&&level;end++){if(header[end]==="(")level++;if(header[end]===")")level--;}
    if(level)throw Error("Unclosed original binder");
    const body=header.slice(at+1,end-1),colon=body.indexOf(":");
    if(colon<0)throw Error("Original binder has no type");
    const group=body.slice(0,colon).trim().split(/\s+/);
    if(!group.every(x=>/^[A-Za-z_][A-Za-z0-9_']*$/.test(x)))throw Error("Unexpected original binder name");
    names.push(...group);at=end;
  }
  while(/\s/.test(header[at]||""))at++;
  if(header[at]!==":")throw Error("Original public result boundary");
  return names;
}
function continueRaw3SpecificBindings(result,records,texts,expected,rootOriginal) {
  const M=Object.fromEntries(records.map(r=>[r.path,r]));
  const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
  const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  const C=(name,pass,detail=null)=>{if(result.checks.some(x=>x.name===name&&x.pass)){if(!pass)throw Error("Retained supplemental binding changed: "+name);return;}result.checks.push({name,pass:!!pass,detail});if(!pass)throw Error("Original raw3 supplemental continuation: "+name);};
  const allTypes=[];
  for(let i=0;i<expected.modules.length;i++) {
    const spec=expected.modules[i],a=result.accepted_modules[i],source=texts[spec.expected_source_member],audit=texts[spec.expected_imported_audit_member];
    C("original target index "+spec.module,spec.index===i);
    C("exact accepted original module "+spec.module,eq(a,spec.original_module_receipt)&&eq(a,rootOriginal.accepted_modules[i]));
    C("exact original accepted object "+spec.module,eq(a.object,spec.object));
    C("expected source and audit Git "+spec.module,M[spec.expected_source_member].git_blob===spec.original_source.source_git_blob&&M[spec.expected_imported_audit_member].git_blob===spec.original_source.audit_git_blob);
    C("exact original direct imports "+spec.module,eq([...source.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),spec.original_source.imports));
    C("direct imported target module "+spec.module,eq([...audit.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),[spec.module]));
    const examples=[...audit.matchAll(/^example\b([\s\S]*?) :=\s*\n\s+([A-Za-z0-9_.]+)([\s\S]*?)(?=\n\n(?:example|#)|(?![\s\S]))/gm)];
    C("complete imported example count "+spec.module,examples.length===a.endpoints.length);
    const localTypes=[];
    for(let j=0;j<a.endpoints.length;j++) {
      const endpoint=a.endpoints[j],short=endpoint.split(".").pop(),start=source.indexOf("theorem "+short),end=source.indexOf(" := by",start);
      C("original public declaration exists "+endpoint,start>=0&&end>start);
      const declaration=source.slice(start,end),header=declaration.slice(("theorem "+short).length),example=examples[j];
      C("exact full imported header "+endpoint,example[1]===header&&example[2]===endpoint);
      const args=example[3].trim().split(/\s+/),binders=raw3BinderNames(header);
      C("exact full application argument order "+endpoint,eq(args,binders),{arguments:args.length});
      localTypes.push({endpoint,full_public_declaration:declaration,full_imported_type:example[1],original_application:example[2]+example[3],argument_count:args.length});
    }
    C("exact audit axiom queries "+spec.module,eq([...audit.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]),a.endpoints));
    C("exact audit type queries "+spec.module,eq([...audit.matchAll(/^#check ([^\n]+)$/gm)].map(m=>m[1]),a.endpoints));
    C("original null target trace/key "+spec.module,a.trace===null&&a.canonical_replay_key===null&&!M[spec.expected_object_member.replace(/\.olean$/,".trace")]);
    allTypes.push({module:spec.module,types:localTypes});
  }
  for(const stage of result.native_stages) {
    const copied=rootOriginal.original_records.find(x=>x.record.name===stage.name);
    C("original root-log stage "+stage.name,!!copied&&eq(Object.fromEntries(Object.entries(copied.record).filter(([k])=>k!=="name")),stage.receipt));
  }
  const failed=expected.failed_original_Q9,originalFailure=Object.fromEntries(Object.entries(failed.compile_receipt).filter(([k])=>k!=="name"));
  C("exact original failed Q9 receipt",eq(originalFailure,result.failed_original.receipt));
  C("failed original Q9 remains unaccepted",failed.accepted===false&&failed.object===null&&failed.replay_started===false&&failed.audit_started===false&&failed.repair_source_included===false);
  C("original failed Q9 source never replaced",failed.source.source_commit==="d450983856f7a337c736129833c13693c1afc52d"&&failed.source.source_sha256==="dbb67cc7897d7bf4c2b65db3a44783f42f551218574eb7d52520176d8c3331c0"&&result.failed_original.source.source_commit===failed.source.source_commit);
  C("no successful whole-cohort record",result.acceptance===null&&result.cohort_receipt===null&&result.attempt.status==="FAILED"&&!M["accepted-targets.json"]);
  C("actual four old modules without new execution",result.context.old_module_count===4&&result.context.source_object_files===8&&result.context.old_builds===0&&result.context.old_replays===0&&result.context.new_tool_builds===0);
  result.full_expanded_types=allTypes;
  return result;
}