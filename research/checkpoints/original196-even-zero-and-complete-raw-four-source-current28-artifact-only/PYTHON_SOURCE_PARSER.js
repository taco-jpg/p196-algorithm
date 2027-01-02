function pythonFunctionSpans(code) {
 const lines=code.split("\n"),starts=[];let offset=0;
 for(let i=0;i<lines.length;i++){const m=lines[i].match(/^def ([A-Za-z0-9_]+)\(/);if(m)starts.push({name:m[1],line:i,start:offset});offset+=lines[i].length+1;}
 const out={};for(const s of starts){let end=s.line+1;while(end<lines.length){const line=lines[end];if(line.trim()&&!line.startsWith("#")&&!/^\s/.test(line))break;end++;}const text=lines.slice(s.line,end).join("\n")+"\n";out[s.name]={...s,end:s.start+text.length,text};}return out;
}
function pythonJSONConstant(code,name) {
 const re=new RegExp("^"+name+" = json\\.loads\\(r?('''|\\\"\\\"\\\")([\\s\\S]*?)\\1\\)","m"),m=code.match(re);
 if(m)return {value:JSON.parse(m[2]),start:m.index,before:m[0]};
 const one=code.match(new RegExp("^"+name+" = json\\.loads\\((\\\"(?:[^\\\"\\\\]|\\\\.)*\\\")\\)$","m"));
 if(one)return {value:JSON.parse(JSON.parse(one[1])),start:one.index,before:one[0]};
 throw Error("Missing exact JSON constant "+name);
}
