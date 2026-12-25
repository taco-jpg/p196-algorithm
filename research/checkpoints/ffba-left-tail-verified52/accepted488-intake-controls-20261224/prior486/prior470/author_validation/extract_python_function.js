function pythonFunctionText(source,name){
 const marker="def "+name+"(";
 const start=source.indexOf(marker);
 if(start<0 || (start!==0 && source[start-1]!=="\n"))throw Error("Missing top-level function "+name);
 const lines=source.slice(start).split("\n");let end=1;
 while(end<lines.length){const line=lines[end];if(line.trim()!==""&&!/^[ \t]/.test(line))break;end++;}
 return lines.slice(0,end).join("\n").trimEnd();
}
