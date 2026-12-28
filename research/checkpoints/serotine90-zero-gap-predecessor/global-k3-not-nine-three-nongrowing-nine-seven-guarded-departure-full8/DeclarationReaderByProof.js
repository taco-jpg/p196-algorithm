function parseDH16Declaration(body,name){
 const re=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m"),m=re.exec(body);if(!m)throw Error("Missing declaration "+name);
 const cut=body.indexOf(":= by",m.index+m[0].length);if(cut<0)throw Error("Missing proof "+name);
 const type=body.slice(m.index+m[0].length,cut).trim();let dep=0,sep=-1;
 for(let j=0;j<type.length;j++){if("([{".includes(type[j]))dep++;if(")]}".includes(type[j]))dep--;if(type[j]===":"&&dep===0){sep=j;break}}
 if(sep<0)throw Error("Missing result "+name);const header=type.slice(0,sep).trim(),result=type.slice(sep+1).trim();const args=[];
 for(let j=0;j<header.length;j++){if(header[j]!=="(")continue;let d=1,k=j+1;for(;k<header.length&&d;k++){if(header[k]==="(")d++;if(header[k]===")")d--;}const g=header.slice(j+1,k-1);args.push(...g.slice(0,g.indexOf(":")).trim().split(/\s+/));j=k-1;}
 let end=body.slice(cut+2).search(/^(?:private (?:theorem|def) |theorem |example\b|#print\b|end\b|\/-)/m);end=end<0?body.length:cut+2+end;
 return{name,type,header,result,args,proof:body.slice(cut+2,end).trim(),declaration:body.slice(m.index,end).trim()};
}