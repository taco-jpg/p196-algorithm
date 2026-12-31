function functionsFromPythonText(text){
 const lines=text.split("\n"),out=[];let offset=0;
 for(let i=0;i<lines.length;i++){const line=lines[i],m=/^def ([A-Za-z_][A-Za-z0-9_]*)\(/.exec(line);if(m){let j=i+1;while(j<lines.length&&(lines[j].trim()===""||/^\s/.test(lines[j])||lines[j].startsWith("#")))j++;let end=j;while(end>i&&(lines[end-1].trim()===""||lines[end-1].startsWith("#")))end--;out.push({name:m[1],text:lines.slice(i,end).join("\n").trimEnd(),offset});}offset+=line.length+1;}
 return out;
}