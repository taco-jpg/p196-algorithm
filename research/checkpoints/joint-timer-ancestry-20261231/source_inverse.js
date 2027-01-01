// Exact all-width inverse cover. Run: node source_inverse.js 12, 14, or 15.
const fs=require("fs"),path=require("path"),T=Number(process.argv[2]||12);
const w=require({12:"./twelve_clock_joint_witness.json",14:"./fourteen_clock_periodic_witness.json",15:"./fifteen_clock_joint_witness.json"}[T]);
const old=fs.readFileSync(path.join(__dirname,"../affine-inverse-contact-20261231/eleven_clock_source_inverse.js"),"utf8");
let s=old.slice(old.indexOf("function inverseCoverage"),old.lastIndexOf("console.log("));
s=s.replace(/const blocks=\[data.P0,.*?data.tail\];/s,"const blocks=data.blocks;").replace("solve(gs,blocks,null)","solve(gs,blocks,data.center)");
let blocks=[],last=0;
for(const loop of w.loops||w.pumps){let i=loop.i??loop.cut,q=loop.values?loop.values[0]:loop.patterns[0][0];if(loop.length&&loop.length!==1)throw Error("non-singleton pump");blocks.push(w.rows[0].q.slice(last,i),{name:loop.name,q,min:0});last=i;}
blocks.push(w.rows[0].q.slice(last));
console.log(JSON.stringify(Function("data",s+"\nreturn inverseCoverage(data,5);")({blocks,center:w.rows[0].center}),null,2));
