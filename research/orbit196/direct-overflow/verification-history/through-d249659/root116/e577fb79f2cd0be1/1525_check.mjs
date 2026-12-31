import fs from 'node:fs';
import crypto from 'node:crypto';
const I=JSON.parse(fs.readFileSync(process.argv[2],'utf8')), checks=[];
const ck=(name,pass)=>checks.push({name,pass:!!pass});
for(const f of [I.source,I.audit]){
 const b=Buffer.from(f.body);ck(f.name+'.bytes',b.length===f.bytes);
 ck(f.name+'.sha256',crypto.createHash('sha256').update(b).digest('hex')===f.sha256);
 ck(f.name+'.git_blob',crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')===f.git_blob);
}
const P=I.plan,G=P.graph;
ck('127 original suppliers',Object.keys(P.providers).length===127);
ck('128 unique nodes',P.topological_order.length===128&&new Set(P.topological_order).size===128);
const pos=new Map(P.topological_order.map((x,i)=>[x,i]));
ck('all project imports closed and topological',Object.entries(G).every(([m,ps])=>ps.every(p=>pos.has(p)&&pos.get(p)<pos.get(m))));
ck('target imports exact',I.source.body.split('\n').filter(x=>x.startsWith('import ')).map(x=>x.slice(7)).join('|')===P.target.imports.join('|'));
ck('no proof holes or custom axioms',!/\b(sorry|admit|axiom|native_decide)\b/.test(I.source.body));
ck('three public targets',(I.source.body.match(/^theorem /gm)||[]).length===3);
for(const x of P.target.theorem_endpoints){const local=x.name.split('.').at(-1);ck(local+'.exact_type',I.source.body.includes('theorem '+local+x.raw_type+' := by'));ck(local+'.full_audit',I.audit.body.includes(x.raw_type+' :=\n  '+x.name+' t n d can head'));}
const carry=(a,b)=>Math.floor((a+b)/10),digit=(a,b)=>(a+b)%10;
const cases=[[3,0,0,1,1,0],[15,0,1,17,1,1],[10,1,1,14,1,1],[7,0,0,3,1,0],[11,0,1,15,1,1],[2,1,1,10,1,1],[15,0,0,7,1,0],[2,0,1,11,0,1],[5,1,0,2,0,0]];
const cells=[];
for(const [y,lo,hi,x,z,next] of cases){const found=[];for(let a=0;a<19;a++)for(let b=0;b<2;b++)if(carry(a,b)===hi&&y===digit(a,lo)+digit(a,b))found.push([a,b,carry(a,lo)]);cells.push({y,lo,hi,expected:[x,z,next],found});ck('NG '+[y,lo,hi],JSON.stringify(found)===JSON.stringify([[x,z,next]]));}
let g31510=0,g7112=0;
for(let a=0;a<19;a++)for(let z=0;z<2;z++){if(carry(12,z)===1&&15===digit(a,1)+digit(12,z))g31510++;if(carry(16,z)!==1||11!==digit(a,1)+digit(16,z))continue;for(let b=0;b<19;b++)for(let w=0;w<2;w++)if(carry(a,w)===z&&2===digit(b,carry(a,1))+digit(a,w))g7112++;}
ck('growing31510 empty',g31510===0);ck('growing7112 empty',g7112===0);
const result={schema:'p196.root116.1525-author-checks.v1',status:checks.every(x=>x.pass)?'SOURCE_CHECKS_PASSED_NATIVE_PENDING':'SOURCE_FINDING',checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,cells,growing:{g31510,g7112},native_actions:0,claim:'Finite calculations and source checks; not Lean verification.'};
fs.writeFileSync(process.argv[3],JSON.stringify(result,null,2)+'\n');
console.log(JSON.stringify({status:result.status,passed:result.passed,failed:result.failed,findings:checks.filter(x=>!x.pass)}));

