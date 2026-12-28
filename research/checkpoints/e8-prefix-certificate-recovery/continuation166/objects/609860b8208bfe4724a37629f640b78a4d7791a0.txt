(function extractPythonDefinitions(s,G){
 const lines=s.split("\n"),offsets=[];let off=0;for(const line of lines){offsets.push(off);off+=line.length+1;}const out=[];
 for(let i=0;i<lines.length;i++){const m=/^( *)def ([A-Za-z_]\w*)\(.*\):$/.exec(lines[i]);if(!m)continue;let j=i+1;while(j<lines.length&&(!lines[j].trim()||/^ */.exec(lines[j])[0].length>m[1].length))j++;
 const end=j<lines.length?offsets[j]:s.length,body=s.slice(offsets[i],end),header=lines[i];
 out.push({name:m[2],qualified_name:m[2]==="redirect_request"?"NoRedirect.redirect_request":["flush","add"].includes(m[2])?"main."+m[2]:m[2],indent:m[1].length,start_line:i+1,end_line_exclusive:j+1,body_start_utf16:offsets[i],body_end_utf16:end,header_start_utf16:offsets[i],header_end_utf16:offsets[i]+header.length,header,body,pin:G.textPin(body)});}
 return out;
})
