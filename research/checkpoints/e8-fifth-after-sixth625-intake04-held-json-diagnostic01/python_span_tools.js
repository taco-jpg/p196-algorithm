(function PythonSpanTools(){
function declarations(source){
 const lines=source.split(/(?<=\n)/),offsets=[];let off=0;for(const l of lines){offsets.push(off);off+=l.length;}
 const out=[];
 for(let i=0;i<lines.length;i++){
  const m=/^( *)(class|def) ([A-Za-z_]\w*)/.exec(lines[i]);if(!m)continue;
  const indent=m[1].length,start=offsets[i],kind=m[2],name=m[3];
  let end=source.length;
  for(let j=i+1;j<lines.length;j++){const t=lines[j];if(!t.trim()||t.trimStart().startsWith("#"))continue;const n=t.length-t.trimStart().length;if(n<=indent){end=offsets[j];break;}}
  while(end>start&&/\s/.test(source[end-1]))end--;
  const headerEnd=source.indexOf("\n",start);const hEnd=headerEnd<0?source.length:headerEnd;
  const text=source.slice(start,end),header=source.slice(start,hEnd);
  out.push({kind,name,indent,start_utf16:start,end_utf16:end,header_end_utf16:hEnd,header,text});
 }
 return out;
}
function inlinePython(workflow){
 const rows=workflow.split(/(?<=\n)/),offs=[];let t=0;for(const l of rows){offs.push(t);t+=l.length;}const out=[];
 for(let i=0;i<rows.length;i++){const m=/^(\s*)python3 - <<'PY'\s*$/.exec(rows[i]);if(!m)continue;const prefix=m[1],start=offs[i+1];let j=i+1;while(j<rows.length&&rows[j].trim()!=="PY")j++;if(j===rows.length)throw Error("unclosed inline");const raw=workflow.slice(start,offs[j]);if(!raw.split("\n").filter(Boolean).every(l=>l.startsWith(prefix)))throw Error("indent");const text=raw.split("\n").map(l=>l.startsWith(prefix)?l.slice(prefix.length):l).join("\n");out.push({index:out.length,start_utf16:start,end_utf16:offs[j],indent:prefix.length,raw,text});i=j;}
 return out;
}
return{declarations,inlinePython};
})()