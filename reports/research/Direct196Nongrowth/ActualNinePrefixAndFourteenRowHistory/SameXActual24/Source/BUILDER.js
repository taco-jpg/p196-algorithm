function buildActualX(I){
  const P=new Function(I.parser_code+";return {decl,prop,spine,compact};")();
  const name="actual196_older_third_nine_prefix_excluded",module=I.module;
  const parentModule="P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory";
  const parentName="actual196_older_third_four_nongrowing_history";
  const oldS=P.decl(I.parentSource.raw,"theorem "+parentName),oldA=P.decl(I.parentAudit.raw,"example");
  const expectedNames=["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"];
  if(JSON.stringify(oldS.names)!==JSON.stringify(expectedNames)||P.compact(oldS.domain)!==P.compact(oldA.domain))throw Error("Parent24 domain");
  function findX(n,out=[]){if(n.kind==="exists"&&P.compact(n.binders)==="(x:Nat→Nat)(T:Nat)")out.push(n);for(const k of["left","right","body"])if(n[k])findX(n[k],out);return out;}
  const sx=findX(P.prop(oldS.result)),ax=findX(P.prop(oldA.result));
  if(sx.length!==1||ax.length!==1)throw Error("SAME X must be unique");
  for(const x of[sx[0],ax[0]]){
    const fields=P.spine(x.body);
    if(fields.length!==12||P.compact(fields[0].raw)!=="Canonical(orbit196(t-12))xT"||P.compact(fields[1].raw)!=="12≤T")throw Error("X record fields");
  }
  const prefix=n=>"["+Array.from({length:n},(_,i)=>"columnSum x T "+i).join(",")+"]";
  const excluded=prefix(9)+" ≠ [10,5,12,11,4,9,13,5,0]";
  const positive="("+prefix(8)+" = [10,5,12,11,4,9,13,5] → 0 < columnSum x T 8)";
  function strengthen(old,x){
    const before=x.body.raw,after="("+before+") ∧\n                  "+excluded+" ∧\n                  "+positive;
    if(old.split(before).length!==2)throw Error("Nonunique record replacement");
    const result=old.replace(before,after);
    if(result.split(after).length!==2||result.replace(after,before)!==old)throw Error("Whole statement inverse");
    P.prop(result);
    return {before,after,result};
  }
  const s=strengthen(oldS.result,sx[0]),a=strengthen(oldA.result,ax[0]);
  const scopeStart=I.parentSource.raw.indexOf("open DecimalDigits"),scopeEnd=I.parentSource.raw.indexOf("\ndef remainingPairs");
  if(scopeStart<0||scopeEnd<scopeStart)throw Error("Inherited scope");
  const scope=I.parentSource.raw.slice(scopeStart,scopeEnd).trim()+"\nopen "+parentModule;
  const imports="import "+parentModule+"\nimport P196.Direct196Nongrowth.Actual196NineColumnImageExclusion";
  const header="theorem "+name+"\n    "+oldS.domain+" :\n    "+s.result;
  const source=imports+"\n\n/-!\nSOURCE_ONLY_UNCOMPILED.\nThis preserves the complete original24 caller and every retained SAME J/K/M/S/V/W/X record.\nOnly the existing t-12 X record is strengthened, using its already-retained canonical\nwitness and width12. The actual196 forbidden-nine supplier is reused without a\nnew predecessor construction, caller premise, finite census or history proof.\n-/\nnamespace "+module+"\n"+scope+"\n\n"+header+" := by\n"+I.proof+"\n#print axioms "+module+"."+name+"\nend "+module+"\n";
  const audit="import "+module+"\n\n"+scope+"\n\nexample\n    "+oldA.domain+" :\n    "+a.result+" := by\n  exact @"+module+"."+name+" "+expectedNames.join(" ")+"\n\n#print axioms "+module+"."+name+"\n";
  const ds=P.decl(source,"theorem "+name),da=P.decl(audit,"example");
  if(JSON.stringify(ds.names)!==JSON.stringify(expectedNames)||P.compact(ds.domain)!==P.compact(oldS.domain)||P.compact(da.domain)!==P.compact(oldA.domain))throw Error("Generated domain changed");
  const endpoint={schema:"p196-same-x-nine-prefix-endpoint-v1",module,endpoint:name,arity:24,arguments:expectedNames,imports:[parentModule,"P196.Direct196Nongrowth.Actual196NineColumnImageExclusion"],whole_source_type:header,whole_expanded_audit_type:"example\n    "+oldA.domain+" :\n    "+a.result,retained_x_fields:12,new_x_fields:[excluded,positive],parent_source:I.parentSource.pin,parent_audit:I.parentAudit.pin,actual_supplier:I.actual_source.pin,status:"SOURCE_ONLY_UNCOMPILED"};
  const inverse={schema:"p196-same-x-nine-prefix-exact-inverse-v1",domain_source:oldS.domain,domain_audit:oldA.domain,source:{old_record:s.before,new_record:s.after},audit:{old_record:a.before,new_record:a.after},rule:"Replace the single new_record with old_record in the corresponding new result; this reconstructs the entire literal parent result byte-for-byte.",all_parent_results_inverse_exact:true,retained_same_witnesses:["j","k","m","s","v","w","x"],new_existential_binders:0,new_caller_hypotheses:0,parent_top_left_unchanged:true};
  return {files:{"ActualElevenOlderThirdNinePrefixExclusion.lean":source,"ImportedAudit.lean":audit,"ENDPOINTS.json":JSON.stringify(endpoint,null,2)+"\n","EXACT_INVERSE.json":JSON.stringify(inverse,null,2)+"\n"},source,audit,endpoint,inverse};
}
