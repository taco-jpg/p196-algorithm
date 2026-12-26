function bindPublicAPI(oldRaw,currentRaw){
 const declarations=s=>{const m=[...s.matchAll(/^(private\s+)?(theorem|def|structure|abbrev) ([A-Za-z0-9_']+)/gm)],out=[];for(let i=0;i<m.length;i++){const x=m[i];if(x[1])continue;let end=i+1<m.length?m[i+1].index:s.length;if(x[2]==="theorem"){const cut=s.indexOf(":= by",x.index);if(cut<0||cut>=end)throw Error("Unsupported theorem proof boundary "+x[3]);end=cut;}out.push({kind:x[2],name:x[3],text:s.slice(x.index,end).trim()});}return out;};
 const a=declarations(oldRaw),b=declarations(currentRaw);
 if(a.length!==b.length)throw Error("Public declaration count differs");
 const checks=a.map((x,i)=>({kind:x.kind,name:x.name,identical:x.kind===b[i].kind&&x.name===b[i].name&&x.text===b[i].text,text:x.text}));
 const header=s=>s.split("\n").filter(x=>/^(import|namespace|open) /.test(x));
 return {checks,old_header:header(oldRaw),current_header:header(currentRaw),header_identical:JSON.stringify(header(oldRaw))===JSON.stringify(header(currentRaw)),all_identical:checks.every(x=>x.identical)};
}