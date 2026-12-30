function runFull15RepairComparison(checkerRaw,inputRaw) {
"use strict";
const I=JSON.parse(inputRaw),{H,U}=new Function(I.utility+"return {H,U};")();
if(H.textPin(checkerRaw).git_blob!=="7516972ee7d36662965e5b9707a532c45fc4dd2c")throw Error("checker pin");
if(H.textPin(inputRaw).git_blob!=="a759b29cb39097e4063f4cde4998d51d20429f23")throw Error("input pin");
return U.json(new Function(checkerRaw+"return reviewThreeGrowing15Repair;")()(I));
}
