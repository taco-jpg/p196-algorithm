function compareKernelParser(oldText,newText,controllerText,pin) {
  const checks=[];function check(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}
  const insertion='    saved_path_kernel: {prefix: "P196_SAVED_PATH_KERNEL", schema: "p196-saved-path-kernel-retained-text-parts-v1"},\n';
  const anchor="  const protocols = {\n";
  check("single prior map anchor",oldText.split(anchor).length===2);
  check("whole exact one-entry forward",oldText.replace(anchor,anchor+insertion)===newText);
  check("whole exact one-entry inverse",newText.replace(anchor+insertion,anchor)===oldText);
  const matches=[...oldText.matchAll(/^  function ([A-Za-z][A-Za-z0-9_]*)\(/gm)];
  const current=[...newText.matchAll(/^  function ([A-Za-z][A-Za-z0-9_]*)\(/gm)];
  check("nine inner functions",matches.length===9&&current.length===9);
  const bodies=matches.map((m,i)=>{
    const end=i+1<matches.length?matches[i+1].index:oldText.indexOf("  return {protocols,",m.index);
    const n=current[i],ne=i+1<current.length?current[i+1].index:newText.indexOf("  return {protocols,",n.index);
    const a=oldText.slice(m.index,end),b=newText.slice(n.index,ne);
    check("complete unchanged "+m[1],m[1]===n[1]&&a===b);
    return{name:m[1],full:a,pin:pin(a)};
  });
  const oldMap=oldText.slice(oldText.indexOf(anchor)+anchor.length,oldText.indexOf("  };"));
  const newMap=newText.slice(newText.indexOf(anchor)+anchor.length,newText.indexOf("  };"));
  check("all nine old protocols exact",newMap===insertion+oldMap&&oldMap.split("\n").filter(x=>/^    [a-z0-9_]+:/.test(x)).length===9);
  check("new map key unique",newText.split("saved_path_kernel:").length===2);
  check("scanner appends exactly one underscore",newText.includes('const prefix = protocol.prefix + "_", found = [];'));
  for(const marker of ["RETAINED_BEGIN_BASE64=","RETAINED_PART_BASE64=","RETAINED_END_BASE64=","SOURCE_RESULT_BASE64="]){
    check("producer marker "+marker,controllerText.includes('"P196_SAVED_PATH_KERNEL_'+marker+'"')&&newText.includes('"'+marker+'"'));
  }
  check("producer retained schema",controllerText.includes('"p196-saved-path-kernel-retained-text-parts-v1"'));
  const d=[...controllerText.matchAll(/^def ([A-Za-z][A-Za-z0-9_]*)\(/gm)];
  const m=d.find(x=>x[1]==="emit_retained_text"),at=d.indexOf(m);
  const emitter=controllerText.slice(m.index,at+1<d.length?d[at+1].index:controllerText.length);
  return{schema:"p196-saved-path-kernel-parser-source-comparison-v1",status:"STATIC_SOURCE_API_PASS_NOT_INVOKED",checks,counts:{checks:checks.length,unchanged_inner_functions:9,old_protocols:9,added_protocols:1},whole_functions:bodies,emitter:{name:"emit_retained_text",full:emitter,pin:pin(emitter)},parser_invocations:0,original_evidence_reads:0};
}