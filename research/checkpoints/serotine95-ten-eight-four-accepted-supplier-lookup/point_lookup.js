function pointLookups(sources, queries) {
  const definitions = {};
  for (const [file, source] of Object.entries(sources)) {
    for (const m of source.matchAll(/def\s+(leaf\d+|fset)\s*:\s*CodeTree\s*:=\s*([^\n]+)/g)) {
      if (m[2].replace(/\.node|\.empty|leaf\d+|\d+|[()\s]/g, "") !== "") throw new Error("Unexpected source syntax");
      if (definitions[m[1]]) throw new Error("Duplicate definition");
      definitions[m[1]] = {file, tokens:m[2].match(/\.node|\.empty|leaf\d+|\d+|[()]/g)};
    }
  }
  function skip(tokens, at) {
    if (tokens[at] !== "(") {
      if(tokens[at] === ".empty" || /^leaf\d+$/.test(tokens[at])) return at+1;
      throw new Error("Unsupported unparenthesized node");
    }
    let depth=1, i=at+1;
    while(i<tokens.length && depth>0) {if(tokens[i]==="(") depth++; if(tokens[i]===")") depth--; i++;}
    if(depth!==0) throw new Error("Unbalanced source syntax");
    return i;
  }
  return queries.map(word => {
    const code=word.reduce((a,d)=>19*a+d,1),path=[];
    let definition="fset",start=0,end=definitions.fset.tokens.length;
    for(let fuel=0;fuel<100;fuel++) {
      const {file,tokens}=definitions[definition];
      while(tokens[start]==="(") {if(tokens[end-1]!==")")throw new Error("Closing syntax");start++;end--;}
      const token=tokens[start];
      if(token===".empty")return {word,code,result:null,path,terminal:"empty"};
      if(/^leaf\d+$/.test(token)){definition=token;if(!definitions[definition])throw new Error("Unbound leaf");start=0;end=definitions[definition].tokens.length;continue;}
      if(token!==".node")throw new Error("Unexpected selected expression");
      const key=Number(tokens[start+1]),rank=Number(tokens[start+2]),left=start+3,right=skip(tokens,left),after=skip(tokens,right);
      if(after!==end||!Number.isSafeInteger(key)||!Number.isSafeInteger(rank))throw new Error("Bad selected node");
      const branch=code<key?"left":code>key?"right":"equal";
      path.push({definition,file,key,rank,branch});
      if(branch==="equal")return {word,code,result:rank,path,terminal:"some"};
      if(branch==="left"){start=left;end=right;}else{start=right;}
    }
    throw new Error("Lookup path limit");
  });
}
