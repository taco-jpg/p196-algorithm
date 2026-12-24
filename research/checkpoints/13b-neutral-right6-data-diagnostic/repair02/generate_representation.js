function repairRightSixLiteral(original,sha256){
"use strict";
const must=(x,m)=>{if(!x)throw Error(m);};
const expected="69a82a94c24116bb771de5f3c7576f6071e9c515d67e57c045a866aa88ced6c1";
must(typeof original==="string"&&sha256(original)===expected,"Exact failed Data source required");
const anchor="def roots : List (List Nat) := ",start=original.indexOf(anchor);
must(start>=0&&original.indexOf(anchor,start+1)===-1,"Unique public roots declaration");
const literalStart=start+anchor.length,close=original.indexOf("\n]\n\ntheorem roots_generated",literalStart);
must(close>literalStart,"Exact roots declaration end");
const literal=original.slice(literalStart,close+2),rows=JSON.parse(literal);
must(Array.isArray(rows)&&rows.length===15610,"Frozen15610 row count");
must(rows.every(r=>Array.isArray(r)&&r.length===6&&r.every(x=>Number.isInteger(x)&&x>=0&&x<=18)),"Literal Nat row shape");
const lines=literal.split("\n");
must(lines[0]==="["&&lines.at(-1)==="]"&&lines.length===15612,"Literal line layout");
const rowTexts=lines.slice(1,-1).map((line,i)=>{
 must(/^  \[[0-9,]+\],?$/.test(line),"Exact numeric row text");
 must(line.endsWith(",")===(i+1<rows.length),"Exact original separator");
 const text=line.slice(2).replace(/,$/,"");
 must(JSON.stringify(JSON.parse(text))===JSON.stringify(rows[i]),"Row text matches data");
 return text;
});
const prefix=original.slice(0,start),suffix=original.slice(close+2);
must(!/rootBlock[0-9]{3}/.test(prefix+suffix),"Fresh private block names");
const names=[],blockTexts=[];
for(let i=0;i<rows.length;i+=32){
 const name="rootBlock"+String(names.length).padStart(3,"0"),part=rowTexts.slice(i,i+32);
 names.push(name);
 blockTexts.push("private def "+name+" : List (List Nat) := [\n"+
  part.map((x,j)=>"  "+x+(j+1<part.length?",":"")).join("\n")+"\n]\n");
}
function balanced(lo,hi){
 if(hi-lo===1)return {text:names[lo],depth:0};
 const mid=lo+Math.floor((hi-lo)/2),l=balanced(lo,mid),r=balanced(mid,hi);
 return{text:"("+l.text+" ++ "+r.text+")",depth:1+Math.max(l.depth,r.depth)};
}
const tree=balanced(0,names.length);
const comment="/- Representation-only repair of the frozen roots literal. Each private block\n"+
 "contains at most32 original rows, in original order. The public roots value is\n"+
 "their balanced append; no candidate generation or transition query is run here.\n"+
 "The existing public equality and partition proofs remain unchanged below. -/\n\n";
const repaired=prefix+comment+blockTexts.join("\n")+"\ndef roots : List (List Nat) :=\n  "+tree.text+suffix;
return {source:repaired,rows,rowTexts,originalLiteral:literal,prefix,suffix,blockNames:names,appendDepth:tree.depth};
}