function inspectNative48SelectedCallClosure(input,H){
 const c=input.controller.raw,old=JSON.parse(input.retained_closure.raw),h=input.checker.raw;
 const names=old.selected_functions,allowedNames=new Set(old.allowed_name_calls),allowedMethods=new Set(old.allowed_methods);
 if(names.length!==10||input.checker.pin.git_blob!=="424020fe9660fabdc394caa1816be8aa7ae6da83"||allowedMethods.has("index"))throw Error("retained exact call policy");
 const chunks=[];let cursor=0,i=0,comments=0,strings=0,formatted=0;
 const blank=s=>s.replace(/[^\r\n]/g," ");
 while(i<c.length){
  if(c[i]==="#"){const e=c.indexOf("\n",i),end=e<0?c.length:e;chunks.push(c.slice(cursor,i),blank(c.slice(i,end)));cursor=end;i=end;comments++;continue;}
  if(c[i]!=="'"&&c[i]!=='"'){i++;continue;}
  const quote=c[i],triple=c.slice(i,i+3)===quote.repeat(3),start=i,delimiter=triple?quote.repeat(3):quote;let j=i+delimiter.length,closed=false;
  while(j<c.length){if(c[j]==="\\"){j+=2;continue;}if(c.slice(j,j+delimiter.length)===delimiter){j+=delimiter.length;closed=true;break;}j++;}
  if(!closed)throw Error("unterminated lexical string "+start);
  const prefix=/([rRuUbBfF]{1,2})$/.exec(c.slice(Math.max(0,start-3),start));
  if(prefix&&/[fF]/.test(prefix[1]))formatted++;
  chunks.push(c.slice(cursor,start),blank(c.slice(start,j)));cursor=j;i=j;strings++;
 }
 chunks.push(c.slice(cursor));const masked=chunks.join("");
 if(masked.length!==c.length)throw Error("mask length");
 const newlineStarts=[0];for(let n=0;n<c.length;n++)if(c[n]==="\n")newlineStarts.push(n+1);
 const lineAt=n=>{let a=0,b=newlineStarts.length;while(a+1<b){const k=(a+b)>>1;if(newlineStarts[k]<=n)a=k;else b=k;}return a+1;};
 const rows=[],unapproved=[],indirect=[];
 for(const name of names){
  const match=new RegExp("^def "+name+"\\(","m").exec(c);if(!match)throw Error("definition "+name);
  const start=match.index,rawEnd=c.indexOf("\ndef ",start+5),end=start+c.slice(start,rawEnd<0?c.length:rawEnd).trimEnd().length;
  const source=c.slice(start,end),mask=masked.slice(start,end),calls=[];
  const re=/(\.)?\b([A-Za-z_][A-Za-z0-9_]*)\s*\(/g;let x;
  while((x=re.exec(mask))){
   const before=mask.slice(Math.max(0,x.index-8),x.index);
   if(!x[1]&&/\bdef\s+$/.test(before))continue;
   if(!x[1]&&["if","elif","while","for","with","except","assert","return","yield","lambda","not","and","or","in"].includes(x[2]))continue;
   let ok=x[1]?allowedMethods.has(x[2]):allowedNames.has(x[2]),qualification=null;
   if(x[1]&&x[2]==="index"){
    const pos=start+x.index,line=lineAt(pos),begin=newlineStarts[line-1],finish=c.indexOf("\n",begin),literal=c.slice(begin,finish<0?c.length:finish);
    ok=literal.includes("n43_prior_controller41.index(")||literal.includes("n43_prior_controller42.index(");
    ok=ok&&input.prior_controller.raw.includes(literal);
    qualification=ok?"REQUIRES_EXACT_FOUR_SHAPE_AST_GUARD":null;
   }
   const call={kind:x[1]?"method":"name",name:x[2],line:lineAt(start+x.index),allowed:ok,qualification};
   calls.push(call);if(!ok)unapproved.push({function:name,...call});
  }
  const indirectMatches=[...mask.matchAll(/[\]\)][ \t]*\(/g)].map(x=>({line:lineAt(start+x.index),shape:x[0]}));
  indirect.push(...indirectMatches.map(x=>({function:name,...x})));
  rows.push({name,source_pin:H.textPin(source),start_utf16:start,end_utf16:end,call_count:calls.length,name_calls:[...new Set(calls.filter(x=>x.kind==="name").map(x=>x.name))].sort(),method_calls:[...new Set(calls.filter(x=>x.kind==="method").map(x=>x.name))].sort(),formatted_strings:0,calls});
 }
 return{schema:"P196_NATIVE48_SELECTED_CALL_CLOSURE_LEXICAL_REVIEW_V1",controller:input.controller.pin,checker:input.checker.pin,retained_closure:input.retained_closure.pin,selected_functions:names,function_count:names.length,allowed_name_calls:old.allowed_name_calls,allowed_methods:old.allowed_methods,rows,call_count:rows.reduce((n,r)=>n+r.call_count,0),unapproved,indirect_call_shapes:indirect,selected_formatted_strings:formatted,masking:{comments,strings,formatted_strings_in_whole_controller:formatted,preserves_length:true},qualification:"Complete selected-function text inspection with strings/comments masked; not a Python parser or executable AST proof. The unchanged actual harness must independently AST-check every selected function and evaluate all pinned predicates.",actual_invocations:0};
}
