function lexicalDeclarations(text,H){
 const lines=text.split("\n"),offsets=[];let off=0;
 for(const line of lines){offsets.push(off);off+=line.length+1;}
 const items=[];const stack=[];
 for(let i=0;i<lines.length;i++){
  const m=/^( *)(def|class) ([A-Za-z_][A-Za-z0-9_]*)\b/.exec(lines[i]);if(!m)continue;
  const indent=m[1].length;while(stack.length&&stack[stack.length-1].indent>=indent)stack.pop();
  const qualified=[...stack.map(x=>x.name),m[3]].join(".");
  let endLine=i+1;while(endLine<lines.length){
   const l=lines[endLine];if(l.trim()!==""&&(/^ */.exec(l)[0].length<=indent))break;endLine++;
  }
  let typeEnd=i;while(!lines[typeEnd].trimEnd().endsWith(":")){typeEnd++;if(typeEnd>=endLine)throw Error("signature "+qualified);}
  const start=offsets[i],end=endLine<lines.length?offsets[endLine]:text.length;
  const headerEnd=offsets[typeEnd]+lines[typeEnd].length;
  const full=text.slice(start,end),type=text.slice(start,headerEnd),separator="\n",body=text.slice(headerEnd+1,end);
  const decoratorLines=[];for(let d=i-1;d>=0&&new RegExp("^ {"+indent+"}@").test(lines[d]);d--)decoratorLines.unshift(lines[d]);
  items.push({name:m[3],qualified_name:qualified,kind:m[2],indent,offset_start:H.utf8(text.slice(0,start)).length,offset_end:H.utf8(text.slice(0,end)).length,full_source:full,full_pin:H.pin(full),type,separator,body,type_pin:H.pin(type),body_pin:H.pin(body),decorators:decoratorLines});
  stack.push({name:m[3],indent});
 }
 return items;
}
