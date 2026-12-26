function extract(s){
 const lines=s.match(/[^\n]*\n|[^\n]+$/g)||[],offs=[0],out=[];
 for(const l of lines)offs.push(offs[offs.length-1]+l.length);
 for(let i=0;i<lines.length;i++){
  const m=/^( *)(def|class) ([A-Za-z_]\w*)\b/.exec(lines[i]);if(!m)continue;
  let end=i+1;while(end<lines.length){const v=lines[end];if(v.trim()&&!/^\s*#/.test(v)&&/^ */.exec(v)[0].length<=m[1].length)break;end++;}
  const parents=out.filter(r=>r.line<i&&r.end>i&&r.indent<m[1].length);
  out.push({name:[...parents.map(p=>p.short),m[3]].join("."),short:m[3],kind:m[2],line:i,end,indent:m[1].length,body:s.slice(offs[i],offs[end])});
 }
 return out.filter(r=>r.kind==="def");
}
