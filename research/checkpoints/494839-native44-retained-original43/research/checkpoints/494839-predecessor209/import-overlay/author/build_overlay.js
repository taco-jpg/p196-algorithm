function buildContextCoreOverlay(originals,pin) {
  const prefix="P196.W20ScalarT240.", outputs=[], operations=[], moves=[];
  const splitSpecs=[
    {old:"Terminal22Selected16CodeOneThirdClosed",core:"Terminal22Selected16CodeOneThirdClosedCore",start:"/-- The surviving phase53 prefix",stop:"/-- An arbitrary actual entry",imports:["Terminal22Selected16CodeOneThirdLateThrough69Actual","Terminal22Selected16Live118ProfileActual"],removeOpen:null},
    {old:"Terminal22Selected16CodeOneThirdPhase45Residual",core:"Terminal22Selected16CodeOneThirdPhase45ResidualCore",start:"def coveredAt45 :",stop:"theorem caps_head27_residual",imports:["Terminal22Selected16CodeOneThirdThrough45Tree45","Terminal22Selected16Phase45Reuse"],removeOpen:"open Terminal22Selected16CodeOneThirdThrough27\n"},
    {old:"Terminal22Selected16CodeOneThirdResidualThrough53Context",core:"Terminal22Selected16CodeOneThirdResidualThrough53Entry",start:"theorem initial45_eq_residual",stop:"theorem caps_head27_cover",imports:["Terminal22Selected16CodeOneThirdResidualThrough53Actual","Terminal22Selected16CodeOneThirdPhase45ResidualCore"],removeOpen:"open Terminal22Selected16CodeOneThirdThrough27\n"}
  ];
  function replaceOnce(text,oldText,newText) {
    const p=text.indexOf(oldText);if(p<0||text.indexOf(oldText,p+1)>=0)throw Error("nonunique replacement");
    return {text:text.slice(0,p)+newText+text.slice(p+oldText.length),position:p,old:oldText,new:newText};
  }
  for(const spec of splitSpecs) {
    const old=originals[spec.old], s=old.text;
    const begin=s.indexOf(spec.start),end=s.indexOf(spec.stop,begin+1);
    if(begin<0||end<=begin)throw Error("split boundaries "+spec.old);
    const block=s.slice(begin,end),ns=/^namespace ([^\n]+)$/m.exec(s)[1];
    let header=s.slice(s.indexOf("namespace "),begin);
    if(spec.removeOpen){if(!header.includes(spec.removeOpen))throw Error("missing open");header=header.replace(spec.removeOpen,"");}
    const core=spec.imports.map(n=>"import "+prefix+n+"\n").join("")+"\n"+header+block+"end "+ns+"\n";
    const coreRec={path:"source/P196/W20ScalarT240/"+spec.core+".lean.txt",module:prefix+spec.core,text:core,pin:pin(core),kind:"EXACT_DECLARATION_RELOCATION_CORE",original_source:old.pin};
    outputs.push(coreRec);
    const importEnd=s.indexOf("\n\n");
    const addedImport="\nimport "+prefix+spec.core;
    const removed=s.slice(0,begin)+s.slice(end);
    const wrapper=removed.slice(0,importEnd)+addedImport+removed.slice(importEnd);
    const wrapperRec={path:"source/P196/W20ScalarT240/"+spec.old+".lean.txt",module:prefix+spec.old,text:wrapper,pin:pin(wrapper),kind:"HISTORICAL_COMPATIBILITY_WRAPPER",original_source:old.pin};
    outputs.push(wrapperRec);
    operations.push({module:wrapperRec.module,original:old.pin,current:wrapperRec.pin,regions:[{position:begin,old:block,new:""},{position:importEnd,old:"",new:addedImport}]});
    operations.push({module:coreRec.module,original:null,current:coreRec.pin,creation:core,origin:{source:old.pin,start_char:begin,end_char:end,complete_moved_block:block,block_pin:pin(block)}});
    moves.push({from:wrapperRec.module,to:coreRec.module,namespace:ns,block_pin:pin(block),names:[...block.matchAll(/^(?:def|theorem|abbrev) ([^\s(:]+)/gm)].map(m=>m[1])});
  }
  for(const [name,oldImport,newImport] of [
    ["Terminal22Selected16FreshPhase45PartitionFinite","Terminal22Selected16CodeOneThirdResidualThrough53Context","Terminal22Selected16CodeOneThirdResidualThrough53Entry"],
    ["Terminal22Selected16FreshPhase45PartitionContext","Terminal22Selected16CodeOneThirdClosed","Terminal22Selected16CodeOneThirdClosedCore"]
  ]) {
    const old=originals[name],r=replaceOnce(old.text,"import "+prefix+oldImport+"\n","import "+prefix+newImport+"\n");
    const out={path:"source/P196/W20ScalarT240/"+name+".lean.txt",module:prefix+name,text:r.text,pin:pin(r.text),kind:"IMPORT_ONLY_SUCCESSOR",original_source:old.pin};outputs.push(out);
    operations.push({module:out.module,original:old.pin,current:out.pin,regions:[{position:r.position,old:r.old,new:r.new}]});
  }
  return {outputs,operations,moves};
}