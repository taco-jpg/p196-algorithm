function ExtractCollectorAPI(text,G){
 const lines=text.split(/(?<=\n)/),start=[];let pos=0;for(const l of lines){start.push(pos);pos+=l.length;}
 const defs=[];
 for(let i=0;i<lines.length;i++){const line=lines[i].replace(/\n$/,""),m=/^( *)def ([A-Za-z_][A-Za-z_0-9]*)\(.*\):$/.exec(line);if(!m)continue;const indent=m[1].length;let j=i+1;for(;j<lines.length;j++){if(lines[j].trim()==="")continue;const n=/^ */.exec(lines[j])[0].length;if(n<=indent)break;}const end=j<lines.length?start[j]:text.length,definition=text.slice(start[i],end);defs.push({name:m[2],indent,header_start_utf16:start[i],header_end_utf16:start[i]+line.length,definition_start_utf16:start[i],definition_end_utf16:end,header:line,header_pin:G.textPin(line),definition,definition_pin:G.textPin(definition)});}
 const cs=text.indexOf("class NoRedirect("),ce=text.indexOf("def sha("),as=text.indexOf("        for aid in "),ae=text.indexOf("        flush()\n        STATE.update(status=",as);
 if(cs<0||ce<cs||as<0||ae<as)throw Error("complete regions missing");
 return{definitions:defs,class_region:{start_utf16:cs,end_utf16:ce,text:text.slice(cs,ce),pin:G.textPin(text.slice(cs,ce))},archive_loop:{start_utf16:as,end_utf16:ae,header:text.slice(as,text.indexOf("\n",as)),body:text.slice(text.indexOf("\n",as)+1,ae),body_pin:G.textPin(text.slice(text.indexOf("\n",as)+1,ae)),text:text.slice(as,ae),pin:G.textPin(text.slice(as,ae))}};
}
