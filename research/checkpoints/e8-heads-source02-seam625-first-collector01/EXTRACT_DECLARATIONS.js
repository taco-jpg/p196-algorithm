(function(s,G){
 const ls=s.match(/.*(?:\n|$)/g).filter(x=>x.length),off=[];let p=0;for(const l of ls){off.push(p);p+=l.length;}off.push(p);const out=[];
 for(let i=0;i<ls.length;i++){const m=/^(\s*)def ([A-Za-z_]\w*)\(/.exec(ls[i]);if(!m)continue;const indent=m[1].length,name=m[2];let j=i+1;while(j<ls.length){const t=ls[j];if(t.trim()&&!t.trimStart().startsWith("#")&&t.match(/^\s*/)[0].length<=indent)break;j++;}const header=ls[i].replace(/\r?\n$/,""),body=s.slice(off[i],off[j]);out.push({name,qualified_name:indent===4?"NoRedirect."+name:indent===8?"main."+name:name,indent,start_line:i+1,end_line_exclusive:j+1,body_start_utf16:off[i],body_end_utf16:off[j],header_start_utf16:off[i],header_end_utf16:off[i]+header.length,header,body,pin:G.textPin(body)});}
 return out;
})
