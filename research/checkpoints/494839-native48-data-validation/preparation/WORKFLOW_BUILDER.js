function buildRootData48Workflow(prior, priorPin, oldInput, newInput, count, bytes, H) {
  const edits=[];
  let s=prior;
  for(const [before,after] of [["Native47","Native48"],["native47","native48"],["NATIVE47","NATIVE48"]]) {
    const occurrences=s.split(before).length-1;
    if(occurrences!==({Native47:1,native47:2,NATIVE47:2})[before])throw Error("Unexpected routing occurrences "+before);
    s=s.split(before).join(after);edits.push({label:"routing",before,after,occurrences});
  }
  function one(label,before,after){
    const offset=s.indexOf(before);
    if(offset<0||s.indexOf(before,offset+before.length)>=0)throw Error("Not one exact edit: "+label);
    s=s.slice(0,offset)+after+s.slice(offset+before.length);
    edits.push({label,offset,before,after});
  }
  one("input pin","INPUT_PIN = "+JSON.stringify(oldInput),"INPUT_PIN = "+JSON.stringify(newInput));
  one("exact document bound",'spec["document_count"] <= 777','spec["document_count"] <= '+count);
  one("exact byte bound",'spec["document_bytes"] <= 124685257','spec["document_bytes"] <= '+bytes);
  let reverse=s;
  for(const e of edits.slice().reverse()){
    if(e.label==="routing"){
      if(reverse.split(e.after).length-1!==e.occurrences)throw Error("Reverse occurrence mismatch");
      reverse=reverse.split(e.after).join(e.before);
    }else{
      if(reverse.slice(e.offset,e.offset+e.after.length)!==e.after)throw Error("Reverse span mismatch");
      reverse=reverse.slice(0,e.offset)+e.before+reverse.slice(e.offset+e.after.length);
    }
  }
  if(reverse!==prior||!H.equal(H.textPin(reverse),priorPin))throw Error("Whole workflow inverse mismatch");
  return {workflow:s,inverse:{
    schema:"P196_DATA48_EXACT_WORKFLOW_INVERSE_V1",
    before:priorPin,after:H.textPin(s),old_input:oldInput,new_input:newInput,edits,
    whole_reverse_identity:H.textPin(reverse),whole_reverse_exact:true,
    checker:{git_blob:"424020fe9660fabdc394caa1816be8aa7ae6da83",bytes:26859,sha256:"6dd12690608a662f36798c908f1f07d930f9dfca163c14be5861124d74740140"},
    checker_bytes_unchanged:true,child_timeout_seconds:300,acquisition_workers:4,
    functions_and_security_guards_unchanged:true,actual_invocations:0
  }};
}
