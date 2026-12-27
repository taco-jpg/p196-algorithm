return function extractFunctionSpans(source) {
 const lines=source.split('\n'), offsets=[];let n=0;
 for(const line of lines){offsets.push(n);n+=line.length+1;}
 const spans=[];
 for(let i=0;i<lines.length;i++){
  const m=lines[i].match(/^([ ]*)def ([A-Za-z_][A-Za-z0-9_]*)\(/);if(!m)continue;
  const indent=m[1].length;let end=lines.length;
  for(let j=i+1;j<lines.length;j++){
   if(!lines[j].trim())continue;
   const leading=lines[j].match(/^ */)[0].length;
   if(leading<=indent){end=j;break;}
  }
  spans.push({name:m[2],indent,start_line:i+1,end_line:end,text:source.slice(offsets[i],offsets[end]??source.length).replace(/\n+$/,'\n')});
 }
 return spans;
};