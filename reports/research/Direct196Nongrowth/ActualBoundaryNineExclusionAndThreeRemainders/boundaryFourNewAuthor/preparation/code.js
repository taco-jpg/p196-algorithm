function enumerate(D){
if(D.schema!=="p196-two-unmatched-boundary-rows-input-v1"||JSON.stringify(D.roots)!=="[[4,18,0,10,0],[4,18,5,0,5]]")throw Error("scope");
const carry=(a,x)=>Math.floor((a+x)/10),digit=(a,x)=>(a+x)%10;
const stats={ng_calls:0,growing_calls:0,tested_column_choices:0},trace=[];
function ng(p,x,y,path){
stats.ng_calls++;if(!p.length)return[{word:[],steps:[]}];
const out=[];for(let a=0;a<19;a++)for(let z=0;z<2;z++){stats.tested_column_choices++;if(carry(a,z)===y&&p[0]===digit(a,x)+digit(a,z)){
 const edge={target:p[0],a,x,y,z,lowNext:carry(a,x),reflectedEquation:carry(a,z),leftDigit:digit(a,x),rightDigit:digit(a,z)};
 for(const tail of ng(p.slice(1),carry(a,x),z,[...path,edge]))out.push({word:[a,...tail.word],steps:[edge,...tail.steps]});
}}return out;
}
function gt(p,previous,x,y){
stats.growing_calls++;if(!p.length){const terminal=[0,1].filter(z=>carry(previous,z)===y);return terminal.length?[{word:[],steps:[],terminal}]:[];}
const out=[];for(let a=0;a<19;a++)for(let z=0;z<2;z++){stats.tested_column_choices++;if(carry(previous,z)===y&&p[0]===digit(a,x)+digit(previous,z)){
const edge={target:p[0],previous,a,x,y,z,lowNext:carry(a,x),reflectedEquation:carry(previous,z),leftDigit:digit(a,x),rightDigit:digit(previous,z)};
for(const tail of gt(p.slice(1),a,carry(a,x),z))out.push({word:[a,...tail.word],steps:[edge,...tail.steps],terminal:tail.terminal});
}}return out;
}
const rows=D.roots.map(root=>{
const nongrowing=ng(root,0,0,[]).filter(x=>(x.word[0]||0)>0);
const v=root[0],a=v<=9?v+9:9;
const growing=0<v&&v<=10?gt(root.slice(1),a,carry(a,0),1).map(x=>({...x,word:[a,...x.word],outer:{target:v,a,low:carry(a,0),reflected:1,equation:1+digit(a,0)}})):[];
return{root,nongrowing,growing,exactList:[...nongrowing,...growing].map(x=>x.word),uniquePredecessors:[...new Map([...nongrowing,...growing].map(x=>[JSON.stringify(x.word),x.word])).values()]};
});
return{schema:"p196-two-unmatched-boundary-rows-result-v1",rows,stats,complete_rows_executed:2,old_middle_row_replayed:false,other_root_rows_replayed:false,finite_prefix_overapproximation_only:true,full_word_or_orbit_existence_claimed:false,native:0};
}
