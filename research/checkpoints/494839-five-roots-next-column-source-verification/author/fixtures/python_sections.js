function pythonSections(textValue,indent){
 const lines=textValue.split("\n"),starts=[];
 for(let i=0;i<lines.length;i++){const m=lines[i].match(new RegExp("^"+" ".repeat(indent)+"def ([A-Za-z_][A-Za-z_0-9]*)\\("));if(m)starts.push({name:m[1],line:i});}
 const out={};for(let k=0;k<starts.length;k++){const a=starts[k];let end=k+1<starts.length?starts[k+1].line:lines.length;
 if(indent===4){for(let i=a.line+1;i<end;i++)if(/^def |^class |^if __name__/.test(lines[i])){end=i;break;}}
 out[a.name]={name:a.name,start:a.line,text:lines.slice(a.line,end).join("\n")};}
 return out;
}