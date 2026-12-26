export function build(inputs) {
  const spec=JSON.parse(inputs["BUILD_SPEC.json"]);
  const review=JSON.parse(inputs["context/ReturnedNine.independent_review.json"]);
  const source=inputs["context/ReturnedNine.lean.txt"];
  const audit=inputs["context/ReturnedNine.ImportedAudit.lean.txt"];
  function must(ok,label){if(!ok)throw Error(label);}
  function once(text,old,value,label){must(text.split(old).length===2,label);return text.replace(old,value);}
  function outerTail(goal){
    let depth=0;
    for(let i=0;i<goal.length;i++){
      if(goal[i]==="("||goal[i]==="[")depth++;
      if(goal[i]===")"||goal[i]==="]")depth--;
      must(depth>=0,"negative goal depth");
      if(goal[i]==="∧"&&depth===0)return goal.slice(i+1).trim();
    }
    throw Error("missing retained-parent conjunction");
  }
  const args=review.public_arguments;
  const parentName=spec.parent_endpoint.split(".").pop();
  const sourceHead="theorem "+parentName+"\n"+args+" :\n";
  const sourceStart=source.indexOf(sourceHead),sourceEnd=source.lastIndexOf(" := by\n  have hparent :=");
  must(sourceStart>=0&&sourceEnd>sourceStart,"parent source boundaries");
  const parentGoal=source.slice(sourceStart+sourceHead.length,sourceEnd);
  const auditHead="example\n"+args+" :\n";
  const auditStart=audit.indexOf(auditHead),auditEnd=audit.lastIndexOf(" := by\n  exact "+spec.parent_endpoint+" ");
  must(auditStart>=0&&auditEnd>auditStart,"parent audit boundaries");
  const expandedParentGoal=audit.slice(auditStart+auditHead.length,auditEnd);
  const second=outerTail(parentGoal),expandedSecond=outerTail(expandedParentGoal);
  const oldConsequence=review.full_new_consequence,oldProfile=review.full_new_profile;
  const prefix=oldConsequence.slice(0,spec.audit_consequence_prefix_length);
  const finalStart=expandedSecond.lastIndexOf(prefix);
  must(finalStart>=0&&expandedSecond.endsWith(spec.audit_latest_suffix),"expanded consequence boundary");
  const oldExpandedConsequence=expandedSecond.slice(finalStart,-spec.audit_latest_suffix.length);
  must(oldExpandedConsequence.split(oldProfile).length===2,"expanded terminal profile uniqueness");
  const newConsequence=once(oldConsequence,oldProfile,spec.new_terminal_profile,"source terminal profile");
  const newExpandedConsequence=once(oldExpandedConsequence,oldProfile,spec.new_terminal_expanded_profile,"audit terminal profile");
  const newSecond=once(second,oldConsequence,"("+oldConsequence+") ∧ ("+newConsequence+")","latest source consequence");
  const newExpandedSecond=once(expandedSecond,oldExpandedConsequence,"("+oldExpandedConsequence+") ∧ ("+newExpandedConsequence+")","latest audit consequence");
  const goal="    ("+parentGoal+") ∧ ("+newSecond+")";
  const expandedGoal="    ("+expandedParentGoal+") ∧ ("+newExpandedSecond+")";
  const copied={};
  for(const name of spec.copied_helpers){
    const start=source.indexOf("private theorem "+name);
    must(start>=0,"helper "+name);
    let end=source.indexOf("private theorem ",start+1);
    if(end<0)end=source.indexOf("theorem "+parentName,start+1);
    must(end>start,"helper end "+name);
    copied[name]=source.slice(start,end);
  }
  const cut=review.full_new_proof.indexOf("    rcases hPBranch with hAt |");
  must(cut>=0,"proof cut");
  let proof=review.full_new_proof.slice(0,cut);
  for(const [old,value] of spec.proof_transformations)proof=once(proof,old,value,"proof delta");
  proof+=spec.proof_suffix;
  const shortName=spec.endpoint.split(".").pop();
  const header="import "+spec.parent_module+"\nimport "+spec.physical_module+"\n\n"+
    "/- "+spec.comments+" -/\nnamespace "+spec.module+"\n"+spec.opens_options;
  const publicHeader="theorem "+shortName+"\n"+args+" :\n"+goal;
  const nativeSource=header+Object.values(copied).join("")+spec.extra_helpers+publicHeader+" := by\n"+proof+
    "\n#print axioms "+spec.endpoint+"\nend "+spec.module+"\n";
  const auditHeader="import "+spec.module+"\n"+spec.opens_options;
  const typeExample="example\n"+args+" :\n"+expandedGoal+" := by\n"+
    "  simpa only ["+spec.row_predicate_full+"] using\n    ("+spec.endpoint+" "+spec.argument_names.join(" ")+")\n";
  const nativeAudit=auditHeader+typeExample+"\n#print axioms "+spec.endpoint+"\n";
  const canonicalAudit=auditHeader+typeExample.trimEnd()+"\n\n#print axioms "+spec.endpoint+"\n";
  must(nativeAudit===canonicalAudit,"both metadata audit renderers");
  return {module:spec.module,endpoint:spec.endpoint,source:nativeSource,audit:nativeAudit,
    audit_header:auditHeader,type_example:typeExample,goal,expanded_goal:expandedGoal,
    parent_goal:parentGoal,parent_expanded_goal:expandedParentGoal,parent_second:second,
    parent_expanded_second:expandedSecond,consequence:newConsequence,
    expanded_consequence:newExpandedConsequence,proof,copied_helpers:copied,
    public_header:publicHeader};
}
