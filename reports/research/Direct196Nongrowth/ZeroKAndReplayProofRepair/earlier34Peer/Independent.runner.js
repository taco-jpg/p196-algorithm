function runEarlier34Comparison(checkerRaw,inputRaw) {
"use strict";
const I=JSON.parse(inputRaw),{H,U}=new Function(I.utility+"return {H,U};")();
if(H.textPin(checkerRaw).git_blob!=="856bef6fb68f11118510be27f4f5309f73c78643")throw Error("checker pin");
if(H.textPin(inputRaw).git_blob!=="87cf66f926cc64b66d810aa108ba831bfb4a8e17")throw Error("input pin");
return U.json(new Function(checkerRaw+"return reviewEarlier34;")()(I));
}
