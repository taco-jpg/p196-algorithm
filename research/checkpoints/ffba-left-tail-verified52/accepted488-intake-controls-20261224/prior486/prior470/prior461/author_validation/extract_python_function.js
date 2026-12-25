function pythonFunctionText(source,name) {
 const lines=source.split("\n"),start=lines.findIndex(x=>x.startsWith("def "+name+"("));
 if(start<0)throw Error("Missing function "+name);
 let end=start+1;
 while(end<lines.length){if(lines[end].trim()&&!/^[ \t]/.test(lines[end]))break;end++;}
 return lines.slice(start,end).join("\n").trimEnd();
}
