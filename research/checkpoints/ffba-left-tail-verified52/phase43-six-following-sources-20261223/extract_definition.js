function namedDefinition(src,name) {
  const lines=src.split("\n");
  const i=lines.findIndex(l=>new RegExp("^(?:def|abbrev) "+name+"(?:\\s|\\()").test(l));
  if(i<0) throw Error("definition absent: "+name);
  let j=i+1;for(;j<lines.length;j++)if(/^(?:def |abbrev |private theorem |theorem |macro |#print |end |\/--|\/-!)/.test(lines[j]))break;
  return lines.slice(i,j).join("\n").trimEnd();
}
