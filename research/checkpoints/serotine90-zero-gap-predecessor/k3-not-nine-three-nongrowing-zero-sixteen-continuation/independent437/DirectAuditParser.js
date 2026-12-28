function parseZeroSixteenAudits437(body) {
  const starts=[...body.matchAll(/^example\b/gm)].map(x=>x.index);
  return starts.map((start,index)=>{
    let end=index+1<starts.length?starts[index+1]:body.length;
    const tail=body.slice(start,end),q=tail.search(/^#print\b/m);if(q>=0)end=start+q;
    const block=body.slice(start,end).trim(),cut=block.lastIndexOf(":=");
    if(cut<0)throw Error("Missing direct-term audit delimiter "+index);
    const type=block.slice("example".length,cut).trim();let depth=0,sep=-1;
    for(let j=0;j<type.length;j++){const c=type[j];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;else if(c===":"&&depth===0){sep=j;break;}}
    if(sep<0)throw Error("Missing audit result "+index);
    const header=type.slice(0,sep).trim(),result=type.slice(sep+1).trim(),args=[];
    for(let j=0;j<header.length;j++){if(header[j]!=="(")continue;let d=1,k=j+1;for(;k<header.length&&d;k++){if(header[k]==="(")d++;else if(header[k]===")")d--;}const group=header.slice(j+1,k-1);const colon=group.indexOf(":");if(colon<0)throw Error("Missing binder colon");args.push(...group.slice(0,colon).trim().split(/\s+/));j=k-1;}
    return {index,header,result,args,proof:block.slice(cut+2).trim(),block};
  });
}
