import P196.N228SpatialEightB.PrefixCertificates.Cut1Depth1.Bindings
import P196.N228SpatialEightB.PrefixCertificates.Cut1Depth1.Phase000
namespace N228SpatialEightB.PrefixCertificates.Cut1Depth1
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
theorem phase001_checked : rowCheckB Cut1Rows.row001 0 plateau label001 label002=true :=
  optimizedRowB_sound Cut1Rows.row001 0 plateau label001 label002 priorIndex
    (empty_prior_cover label002 rfl) (by decide +kernel)
#print axioms phase001_checked
theorem phase002_checked : rowCheckB Cut1Rows.row002 0 plateau label002 label003=true :=
  optimizedRowB_sound Cut1Rows.row002 0 plateau label002 label003 priorIndex
    (empty_prior_cover label003 rfl) (by decide +kernel)
#print axioms phase002_checked
theorem phase003_checked : rowCheckB Cut1Rows.row003 0 plateau label003 label004=true :=
  optimizedRowB_sound Cut1Rows.row003 0 plateau label003 label004 priorIndex
    (empty_prior_cover label004 rfl) (by decide +kernel)
#print axioms phase003_checked
theorem phase004_checked : rowCheckB Cut1Rows.row004 0 plateau label004 label005=true :=
  optimizedRowB_sound Cut1Rows.row004 0 plateau label004 label005 priorIndex
    (empty_prior_cover label005 rfl) (by decide +kernel)
#print axioms phase004_checked
theorem phase005_checked : rowCheckB Cut1Rows.row005 0 plateau label005 label006=true :=
  optimizedRowB_sound Cut1Rows.row005 0 plateau label005 label006 priorIndex
    (empty_prior_cover label006 rfl) (by decide +kernel)
#print axioms phase005_checked
theorem phase006_checked : rowCheckB Cut1Rows.row006 0 plateau label006 label007=true :=
  optimizedRowB_sound Cut1Rows.row006 0 plateau label006 label007 priorIndex
    (empty_prior_cover label007 rfl) (by decide +kernel)
#print axioms phase006_checked
theorem phase007_checked : rowCheckB Cut1Rows.row007 0 plateau label007 label008=true :=
  optimizedRowB_sound Cut1Rows.row007 0 plateau label007 label008 priorIndex
    (empty_prior_cover label008 rfl) (by decide +kernel)
#print axioms phase007_checked
theorem phase008_checked : rowCheckB Cut1Rows.row008 0 plateau label008 label009=true :=
  optimizedRowB_sound Cut1Rows.row008 0 plateau label008 label009 priorIndex
    (empty_prior_cover label009 rfl) (by decide +kernel)
#print axioms phase008_checked
theorem phase009_checked : rowCheckB Cut1Rows.row009 0 plateau label009 label010=true :=
  optimizedRowB_sound Cut1Rows.row009 0 plateau label009 label010 priorIndex
    (empty_prior_cover label010 rfl) (by decide +kernel)
#print axioms phase009_checked
theorem phase010_checked : rowCheckB Cut1Rows.row010 0 plateau label010 label011=true :=
  optimizedRowB_sound Cut1Rows.row010 0 plateau label010 label011 priorIndex
    (empty_prior_cover label011 rfl) (by decide +kernel)
#print axioms phase010_checked
theorem phase011_checked : rowCheckB Cut1Rows.row011 0 plateau label011 label012=true :=
  optimizedRowB_sound Cut1Rows.row011 0 plateau label011 label012 priorIndex
    (empty_prior_cover label012 rfl) (by decide +kernel)
#print axioms phase011_checked
theorem phase012_checked : rowCheckB Cut1Rows.row012 0 plateau label012 label013=true :=
  optimizedRowB_sound Cut1Rows.row012 0 plateau label012 label013 priorIndex
    (empty_prior_cover label013 rfl) (by decide +kernel)
#print axioms phase012_checked
theorem phase013_checked : rowCheckB Cut1Rows.row013 0 plateau label013 label014=true :=
  optimizedRowB_sound Cut1Rows.row013 0 plateau label013 label014 priorIndex
    (empty_prior_cover label014 rfl) (by decide +kernel)
#print axioms phase013_checked
theorem phase014_checked : rowCheckB Cut1Rows.row014 0 plateau label014 label015=true :=
  optimizedRowB_sound Cut1Rows.row014 0 plateau label014 label015 priorIndex
    (empty_prior_cover label015 rfl) (by decide +kernel)
#print axioms phase014_checked
theorem phase015_checked : rowCheckB Cut1Rows.row015 0 plateau label015 label016=true :=
  optimizedRowB_sound Cut1Rows.row015 0 plateau label015 label016 priorIndex
    (empty_prior_cover label016 rfl) (by decide +kernel)
#print axioms phase015_checked
theorem phase016_checked : rowCheckB Cut1Rows.row016 0 plateau label016 label017=true :=
  optimizedRowB_sound Cut1Rows.row016 0 plateau label016 label017 priorIndex
    (empty_prior_cover label017 rfl) (by decide +kernel)
#print axioms phase016_checked
theorem phase017_checked : rowCheckB Cut1Rows.row017 0 plateau label017 label018=true :=
  optimizedRowB_sound Cut1Rows.row017 0 plateau label017 label018 priorIndex
    (empty_prior_cover label018 rfl) (by decide +kernel)
#print axioms phase017_checked
theorem phase018_checked : rowCheckB Cut1Rows.row018 0 plateau label018 label019=true :=
  optimizedRowB_sound Cut1Rows.row018 0 plateau label018 label019 priorIndex
    (empty_prior_cover label019 rfl) (by decide +kernel)
#print axioms phase018_checked
end N228SpatialEightB.PrefixCertificates.Cut1Depth1
