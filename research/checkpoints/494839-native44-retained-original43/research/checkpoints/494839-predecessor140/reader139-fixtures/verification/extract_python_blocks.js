function pythonBlocks(text,H){
 const lines=text.split("\n"),defs=[];
 for(let i=0;i<lines.length;i++){const m=lines[i].match(/^(\s*)def ([A-Za-z_]\w*)\(/);if(!m)continue;const indent=m[1].length;let end=lines.length;for(let j=i+1;j<lines.length;j++){if(!lines[j].trim())continue;if(lines[j].match(/^\s*/)[0].length<=indent){end=j;break;}}let start=i;while(start>0&&new RegExp("^ {"+indent+"}@").test(lines[start-1]))start--;const full=lines.slice(start,end).join("\n");defs.push({name:m[2],indent,line:i+1,end_line:end,signature:lines[i].trim(),full,full_pin:H.pin(full)});}
 return defs;
}
