function literalDeclaration(text,name){
  const token="theorem "+name, start=text.indexOf(token);
  if(start<0||text.indexOf(token,start+token.length)>=0)throw Error("nonunique literal "+name);
  const end=text.indexOf(":= by",start);if(end<0)throw Error("missing proof");
  const chunk=text.slice(start,end);let depth=0,colon=-1;
  for(let p=token.length;p<chunk.length;p++){const c=chunk[p];if(c==="("||c==="["||c==="{")depth++;if(c===")"||c==="]"||c==="}")depth--;if(depth<0)throw Error("negative header depth");if(c===":"&&depth===0){colon=p;break;}}
  if(colon<0)throw Error("missing result colon");return{header:chunk.slice(0,colon),result:chunk.slice(colon+1).trim()};
}
