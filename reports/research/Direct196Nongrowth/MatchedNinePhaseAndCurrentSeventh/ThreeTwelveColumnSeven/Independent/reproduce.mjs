async function reproduce(readBlob) {
 const program=await readBlob("2c5eeef00c072b2cb6854ddbea759f9659718d37");
 const parts=["9ee92a400256350fd1e8e690551ef05711e42b57","799242784378534e43f7fb6e312225a2db44aeac","679a29b00204853d68cc5c28318e9b446100335c","fc912415f90b0ed6867ea088a3970f69aedcf270"];
 let raw=""; for(const sha of parts)raw+=await readBlob(sha);
 const input=JSON.parse(raw),expected=await readBlob("aff49538c911f007f80ca184759ed6dce9258664");
 const a=JSON.stringify(new Function("input",program)(input),null,2)+"\n";
 const b=JSON.stringify(new Function("input",program)(input),null,2)+"\n";
 if(a!==expected||b!==expected)throw Error("whole-report mismatch");
 return {status:"PASS_SOURCE_ONLY_UNCOMPILED",runs:2,whole_reports_equal:true};
}
