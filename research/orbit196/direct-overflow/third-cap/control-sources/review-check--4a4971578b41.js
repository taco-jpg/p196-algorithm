return (function(I){
const out=[],ck=(name,v)=>out.push({name,pass:!!v}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=s=>s.replace(/\s/g,""),J=k=>JSON.parse(I[k]),s=I.source,c=J("contracts"),p=J("plan"),rows=J("rows").root_rows;
ck("Certificate namespace explicitly open",s.includes("open SevenColumn SevenColumnProjection SevenColumn.Certificate"));
ck("no proof holes",!/\b(?:sorry|admit|sorryAx|native_decide)\b|^\s*axiom\b/m.test(s));
for(const t of c.public_theorems){const a=s.indexOf("theorem "+t.name)+("theorem "+t.name).length;ck("whole source type "+t.name,compact(s.slice(a,s.indexOf(":=",a)))===compact(t.type));ck("whole full audit "+t.name,compact(I.full).includes(compact("example "+t.type+":=")));ck("imported query "+t.name,I.imported.includes("#check Direct196Overflow.BFourteenTwoEightNineCap."+t.name));}
const D=[14,2,8,9,8,18,1],A=[7,1,4,4,14,8,10],B=[3,10,11,11,16,13,14],cs=JSON.parse(c.public_definitions[0].body);
ck("whole raw D",eq(rows[0].word,D)&&eq(rows[0].all,[A]));ck("whole raw A",eq(rows[1].word,A)&&eq(rows[1].all,[B]));ck("whole13 raw B",eq(rows[2].word,B)&&eq(rows[2].all,cs)&&cs.length===13);ck("blocked oldest retained",eq(rows[2].blocked,[cs[0]])&&eq(cs[0],[1,15,5,5,18,6,7]));
for(let k=1;k<cs.length;k++){const h=J("survey").unique_short_blocks.filter(x=>eq(x.rows,[D,A,B,cs[k]]));ck("same saved chronological block "+k,h.length===1&&h[0].edges===3&&h[0].trace.at(-1).length===0);}
const keys=new Set([I.keysData0,I.keysData1,I.keysTree].flatMap(x=>[...x.matchAll(/\.node\s+(\d+)\s+0\b/g)].map(m=>Number(m[1]))));ck("original4194 and7510 absent",keys.size===4194&&!keys.has(7510)&&[1,15,5].reduce((a,x)=>19*a+x,1)===7510);
for(const[n,l,r]of[[3,0,2],[4,0,3],[5,0,4],[6,0,5],[7,0,6],[8,1,6],[9,2,6],[10,3,6]])ck("valid reflected inequality "+n,l<n&&r<n&&n-1-l===r&&D[l]!==D[r]);
ck("same actual oldest canonical witness",s.includes("(((t-1)-1)-1) nC c canC (by omega)"));
ck("all three same physical maps",["stepC.1 stepC.2","stepB.1 stepB.2","stepA.1 stepA.2"].every(x=>s.includes(x)));
ck("source numeric width from canonical equality",s.includes("numeric196_width_bounds t")&&s.includes("canonical_unique can canE")&&s.includes("have clock : 15 ≤ t := by omega"));
ck("guard-free actual endpoint",c.public_theorems[2].args==="t n d can head"&&!/\b(clock|room|member|step)\b/.test(c.public_theorems[2].type));
ck("83 old provider rows exact",Object.keys(p.providers).length===83&&Object.entries(J("actualPlan").providers).every(([m,r])=>eq(r,p.providers[m])));
ck("new source remains uncompiled",p.targets[0].object===null&&p.targets[0].status==="SOURCE_ONLY_UNCOMPILED");
return{schema:"P196_ROOT972_THIRD_DISTINCT_SOURCE_CHECK_V1",checks:out.length,failed:out.filter(x=>!x.pass).length,comparisons:out,native_actions:0};
})(I);