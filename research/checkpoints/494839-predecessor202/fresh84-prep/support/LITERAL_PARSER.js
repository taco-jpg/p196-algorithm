function extractDeclaration(text,name) {
 const escaped=name.replace(/[.*+?^$()|[\]\\]/g,"\\$&");
 const re=new RegExp("^(?:(?:private|protected|noncomputable)\\s+)?(?:def|theorem|abbrev|inductive)\\s+"+escaped+"(?=\\s|:)","m");
 const m=re.exec(text);if(!m)throw Error("declaration "+name);
 const start=m.index,rest=text.slice(start+m[0].length),endm=/\n(?:(?:(?:private|protected|noncomputable)\s+)?(?:def|theorem|abbrev|inductive)\s|#print\b|end\b|\/--)/.exec(rest);
 const end=endm?start+m[0].length+endm.index:text.length;
 const full=text.slice(start,end).trimEnd();
 return {name,full,start,end:start+full.length};
}
function literalTree(body) {
 let i=0;const ws=()=>{while(/\s/.test(body[i]||"")&&i<body.length)i++;};
 function take(tok){ws();if(!body.startsWith(tok,i))throw Error("expected "+tok+" at "+i);i+=tok.length;}
 function row(){ws();if(body[i]!=="[")throw Error("row");const j=body.indexOf("]",i);if(j<0)throw Error("rowend");const raw=body.slice(i,j+1);if(!/^\[(?:\d+(?:,\s*\d+)*)?\]$/.test(raw))throw Error("rowliteral");i=j+1;return JSON.parse(raw);}
 function tree(){ws();if(body[i]==="("){i++;const a=tree();take(")");return a;}if(body.startsWith(".empty",i)){i+=6;return [];}take(".node");const l=tree(),v=row(),r=tree();return [...l,v,...r];}
 const rows=tree();ws();if(i!==body.length)throw Error("tree trailing "+body.slice(i,i+40));return rows;
}
