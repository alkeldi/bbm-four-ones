import BBM.Cubes.SecondDigit.OrbitProof
import BBM.Cubes.SecondDigit.OrbitSegmentA
import BBM.Cubes.SecondDigit.OrbitSegmentB
import BBM.Cubes.SecondDigit.OrbitSegmentC

/-! Joining the kernel-verified segments and dispatching the 54 triples.
Only the modular data supplied in OrbitData.lean are used here. -/

namespace BBM.Cubes.SecondDigit

set_option maxHeartbeats 2000000

private theorem cover102 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row102, t.Hit k := by
  have hm : divides 6395203 row102 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run102_0)
            (checked hm run102_512))
          (Segment.append
            (checked hm run102_1024)
            (Segment.append
              (checked hm run102_1536)
              (checked hm run102_2048))))
        (Segment.append
          (Segment.append
            (checked hm run102_2560)
            (Segment.append
              (checked hm run102_3072)
              (checked hm run102_3584)))
          (Segment.append
            (checked hm run102_4096)
            (Segment.append
              (checked hm run102_4608)
              (checked hm run102_5120)))))
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run102_5632)
            (Segment.append
              (checked hm run102_6144)
              (checked hm run102_6656)))
          (Segment.append
            (checked hm run102_7168)
            (Segment.append
              (checked hm run102_7680)
              (checked hm run102_8192))))
        (Segment.append
          (Segment.append
            (checked hm run102_8704)
            (Segment.append
              (checked hm run102_9216)
              (checked hm run102_9728)))
          (Segment.append
            (checked hm run102_10240)
            (Segment.append
              (checked hm run102_10752)
              (checked hm run102_11264))))))
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run102_11776)
            (checked hm run102_12288))
          (Segment.append
            (checked hm run102_12800)
            (Segment.append
              (checked hm run102_13312)
              (checked hm run102_13824))))
        (Segment.append
          (Segment.append
            (checked hm run102_14336)
            (Segment.append
              (checked hm run102_14848)
              (checked hm run102_15360)))
          (Segment.append
            (checked hm run102_15872)
            (Segment.append
              (checked hm run102_16384)
              (checked hm run102_16896)))))
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run102_17408)
            (Segment.append
              (checked hm run102_17920)
              (checked hm run102_18432)))
          (Segment.append
            (checked hm run102_18944)
            (Segment.append
              (checked hm run102_19456)
              (checked hm run102_19968))))
        (Segment.append
          (Segment.append
            (checked hm run102_20480)
            (Segment.append
              (checked hm run102_20992)
              (checked hm run102_21504)))
          (Segment.append
            (checked hm run102_22016)
            (Segment.append
              (checked hm run102_22528)
              (checked hm run102_23040)))))))
  exact close (by decide) (empty row102 6395203 512) loop (by decide) hk

private theorem cover105 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row105, t.Hit k := by
  have hm : divides 2863171 row105 = true := by decide +kernel
  have loop := (Segment.append
    (checked hm run105_1)
    (Segment.append
      (checked hm run105_513)
      (checked hm run105_1025)))
  exact close (by decide) (checked hm run105_0) loop (by decide) hk

private theorem cover108 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row108, t.Hit k := by
  have hm : divides 5772259 row108 = true := by decide +kernel
  have loop := (checked hm run108_4)
  exact close (by decide) (checked hm run108_0) loop (by decide) hk

private theorem cover132 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row132, t.Hit k := by
  have hm : divides 3703339 row132 = true := by decide +kernel
  have loop := (checked hm run132_0)
  exact close (by decide) (empty row132 3703339 512) loop (by decide) hk

private theorem cover135 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row135, t.Hit k := by
  have hm : divides 6193963 row135 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (Segment.append
          (checked hm run135_0)
          (checked hm run135_512))
        (Segment.append
          (checked hm run135_1024)
          (checked hm run135_1536)))
      (Segment.append
        (Segment.append
          (checked hm run135_2048)
          (checked hm run135_2560))
        (Segment.append
          (checked hm run135_3072)
          (Segment.append
            (checked hm run135_3584)
            (checked hm run135_4096)))))
    (Segment.append
      (Segment.append
        (Segment.append
          (checked hm run135_4608)
          (checked hm run135_5120))
        (Segment.append
          (checked hm run135_5632)
          (checked hm run135_6144)))
      (Segment.append
        (Segment.append
          (checked hm run135_6656)
          (checked hm run135_7168))
        (Segment.append
          (checked hm run135_7680)
          (Segment.append
            (checked hm run135_8192)
            (checked hm run135_8704))))))
  exact close (by decide) (empty row135 6193963 512) loop (by decide) hk

private theorem cover138 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row138, t.Hit k := by
  have hm : divides 187183 row138 = true := by decide +kernel
  have loop := (checked hm run138_0)
  exact close (by decide) (empty row138 187183 512) loop (by decide) hk

private theorem cover162 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row162, t.Hit k := by
  have hm : divides 5899627 row162 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run162_0)
                (checked hm run162_512))
              (Segment.append
                (checked hm run162_1024)
                (Segment.append
                  (checked hm run162_1536)
                  (checked hm run162_2048))))
            (Segment.append
              (Segment.append
                (checked hm run162_2560)
                (checked hm run162_3072))
              (Segment.append
                (checked hm run162_3584)
                (Segment.append
                  (checked hm run162_4096)
                  (checked hm run162_4608)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run162_5120)
                (checked hm run162_5632))
              (Segment.append
                (checked hm run162_6144)
                (Segment.append
                  (checked hm run162_6656)
                  (checked hm run162_7168))))
            (Segment.append
              (Segment.append
                (checked hm run162_7680)
                (checked hm run162_8192))
              (Segment.append
                (checked hm run162_8704)
                (Segment.append
                  (checked hm run162_9216)
                  (checked hm run162_9728))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run162_10240)
                (checked hm run162_10752))
              (Segment.append
                (checked hm run162_11264)
                (Segment.append
                  (checked hm run162_11776)
                  (checked hm run162_12288))))
            (Segment.append
              (Segment.append
                (checked hm run162_12800)
                (checked hm run162_13312))
              (Segment.append
                (checked hm run162_13824)
                (Segment.append
                  (checked hm run162_14336)
                  (checked hm run162_14848)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run162_15360)
                (checked hm run162_15872))
              (Segment.append
                (checked hm run162_16384)
                (Segment.append
                  (checked hm run162_16896)
                  (checked hm run162_17408))))
            (Segment.append
              (Segment.append
                (checked hm run162_17920)
                (checked hm run162_18432))
              (Segment.append
                (checked hm run162_18944)
                (Segment.append
                  (checked hm run162_19456)
                  (checked hm run162_19968)))))))
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run162_20480)
                (checked hm run162_20992))
              (Segment.append
                (checked hm run162_21504)
                (Segment.append
                  (checked hm run162_22016)
                  (checked hm run162_22528))))
            (Segment.append
              (Segment.append
                (checked hm run162_23040)
                (checked hm run162_23552))
              (Segment.append
                (checked hm run162_24064)
                (Segment.append
                  (checked hm run162_24576)
                  (checked hm run162_25088)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run162_25600)
                (checked hm run162_26112))
              (Segment.append
                (checked hm run162_26624)
                (Segment.append
                  (checked hm run162_27136)
                  (checked hm run162_27648))))
            (Segment.append
              (Segment.append
                (checked hm run162_28160)
                (checked hm run162_28672))
              (Segment.append
                (checked hm run162_29184)
                (Segment.append
                  (checked hm run162_29696)
                  (checked hm run162_30208))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run162_30720)
                (checked hm run162_31232))
              (Segment.append
                (checked hm run162_31744)
                (Segment.append
                  (checked hm run162_32256)
                  (checked hm run162_32768))))
            (Segment.append
              (Segment.append
                (checked hm run162_33280)
                (checked hm run162_33792))
              (Segment.append
                (checked hm run162_34304)
                (Segment.append
                  (checked hm run162_34816)
                  (checked hm run162_35328)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run162_35840)
                (checked hm run162_36352))
              (Segment.append
                (checked hm run162_36864)
                (Segment.append
                  (checked hm run162_37376)
                  (checked hm run162_37888))))
            (Segment.append
              (Segment.append
                (checked hm run162_38400)
                (checked hm run162_38912))
              (Segment.append
                (checked hm run162_39424)
                (Segment.append
                  (checked hm run162_39936)
                  (checked hm run162_40448))))))))
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run162_40960)
                (checked hm run162_41472))
              (Segment.append
                (checked hm run162_41984)
                (Segment.append
                  (checked hm run162_42496)
                  (checked hm run162_43008))))
            (Segment.append
              (Segment.append
                (checked hm run162_43520)
                (checked hm run162_44032))
              (Segment.append
                (checked hm run162_44544)
                (Segment.append
                  (checked hm run162_45056)
                  (checked hm run162_45568)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run162_46080)
                (checked hm run162_46592))
              (Segment.append
                (checked hm run162_47104)
                (Segment.append
                  (checked hm run162_47616)
                  (checked hm run162_48128))))
            (Segment.append
              (Segment.append
                (checked hm run162_48640)
                (checked hm run162_49152))
              (Segment.append
                (checked hm run162_49664)
                (Segment.append
                  (checked hm run162_50176)
                  (checked hm run162_50688))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run162_51200)
                (checked hm run162_51712))
              (Segment.append
                (checked hm run162_52224)
                (Segment.append
                  (checked hm run162_52736)
                  (checked hm run162_53248))))
            (Segment.append
              (Segment.append
                (checked hm run162_53760)
                (checked hm run162_54272))
              (Segment.append
                (checked hm run162_54784)
                (Segment.append
                  (checked hm run162_55296)
                  (checked hm run162_55808)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run162_56320)
                (checked hm run162_56832))
              (Segment.append
                (checked hm run162_57344)
                (Segment.append
                  (checked hm run162_57856)
                  (checked hm run162_58368))))
            (Segment.append
              (Segment.append
                (checked hm run162_58880)
                (checked hm run162_59392))
              (Segment.append
                (checked hm run162_59904)
                (Segment.append
                  (checked hm run162_60416)
                  (checked hm run162_60928)))))))
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run162_61440)
                (checked hm run162_61952))
              (Segment.append
                (checked hm run162_62464)
                (Segment.append
                  (checked hm run162_62976)
                  (checked hm run162_63488))))
            (Segment.append
              (Segment.append
                (checked hm run162_64000)
                (checked hm run162_64512))
              (Segment.append
                (checked hm run162_65024)
                (Segment.append
                  (checked hm run162_65536)
                  (checked hm run162_66048)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run162_66560)
                (checked hm run162_67072))
              (Segment.append
                (checked hm run162_67584)
                (Segment.append
                  (checked hm run162_68096)
                  (checked hm run162_68608))))
            (Segment.append
              (Segment.append
                (checked hm run162_69120)
                (checked hm run162_69632))
              (Segment.append
                (checked hm run162_70144)
                (Segment.append
                  (checked hm run162_70656)
                  (checked hm run162_71168))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run162_71680)
                (checked hm run162_72192))
              (Segment.append
                (checked hm run162_72704)
                (Segment.append
                  (checked hm run162_73216)
                  (checked hm run162_73728))))
            (Segment.append
              (Segment.append
                (checked hm run162_74240)
                (checked hm run162_74752))
              (Segment.append
                (checked hm run162_75264)
                (Segment.append
                  (checked hm run162_75776)
                  (checked hm run162_76288)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run162_76800)
                (checked hm run162_77312))
              (Segment.append
                (checked hm run162_77824)
                (Segment.append
                  (checked hm run162_78336)
                  (checked hm run162_78848))))
            (Segment.append
              (Segment.append
                (checked hm run162_79360)
                (Segment.append
                  (checked hm run162_79872)
                  (checked hm run162_80384)))
              (Segment.append
                (checked hm run162_80896)
                (Segment.append
                  (checked hm run162_81408)
                  (checked hm run162_81920)))))))))
  exact close (by decide) (empty row162 5899627 512) loop (by decide) hk

private theorem cover165 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row165, t.Hit k := by
  have hm : divides 5763691 row165 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (checked hm run165_0)
      (Segment.append
        (checked hm run165_512)
        (checked hm run165_1024)))
    (Segment.append
      (Segment.append
        (checked hm run165_1536)
        (checked hm run165_2048))
      (Segment.append
        (checked hm run165_2560)
        (checked hm run165_3072))))
  exact close (by decide) (empty row165 5763691 512) loop (by decide) hk

private theorem cover168 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row168, t.Hit k := by
  have hm : divides 3099403 row168 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (checked hm run168_0)
        (Segment.append
          (checked hm run168_512)
          (checked hm run168_1024)))
      (Segment.append
        (Segment.append
          (checked hm run168_1536)
          (checked hm run168_2048))
        (Segment.append
          (checked hm run168_2560)
          (checked hm run168_3072))))
    (Segment.append
      (Segment.append
        (checked hm run168_3584)
        (Segment.append
          (checked hm run168_4096)
          (checked hm run168_4608)))
      (Segment.append
        (Segment.append
          (checked hm run168_5120)
          (checked hm run168_5632))
        (Segment.append
          (checked hm run168_6144)
          (checked hm run168_6656)))))
  exact close (by decide) (empty row168 3099403 512) loop (by decide) hk

private theorem cover402 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row402, t.Hit k := by
  have hm : divides 2863171 row402 = true := by decide +kernel
  have loop := (Segment.append
    (checked hm run402_1)
    (Segment.append
      (checked hm run402_513)
      (checked hm run402_1025)))
  exact close (by decide) (checked hm run402_0) loop (by decide) hk

private theorem cover405 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row405, t.Hit k := by
  have hm : divides 5772259 row405 = true := by decide +kernel
  have loop := (checked hm run405_4)
  exact close (by decide) (checked hm run405_0) loop (by decide) hk

private theorem cover408 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row408, t.Hit k := by
  have hm : divides 6395203 row408 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run408_0)
            (checked hm run408_512))
          (Segment.append
            (checked hm run408_1024)
            (Segment.append
              (checked hm run408_1536)
              (checked hm run408_2048))))
        (Segment.append
          (Segment.append
            (checked hm run408_2560)
            (Segment.append
              (checked hm run408_3072)
              (checked hm run408_3584)))
          (Segment.append
            (checked hm run408_4096)
            (Segment.append
              (checked hm run408_4608)
              (checked hm run408_5120)))))
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run408_5632)
            (Segment.append
              (checked hm run408_6144)
              (checked hm run408_6656)))
          (Segment.append
            (checked hm run408_7168)
            (Segment.append
              (checked hm run408_7680)
              (checked hm run408_8192))))
        (Segment.append
          (Segment.append
            (checked hm run408_8704)
            (Segment.append
              (checked hm run408_9216)
              (checked hm run408_9728)))
          (Segment.append
            (checked hm run408_10240)
            (Segment.append
              (checked hm run408_10752)
              (checked hm run408_11264))))))
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run408_11776)
            (checked hm run408_12288))
          (Segment.append
            (checked hm run408_12800)
            (Segment.append
              (checked hm run408_13312)
              (checked hm run408_13824))))
        (Segment.append
          (Segment.append
            (checked hm run408_14336)
            (Segment.append
              (checked hm run408_14848)
              (checked hm run408_15360)))
          (Segment.append
            (checked hm run408_15872)
            (Segment.append
              (checked hm run408_16384)
              (checked hm run408_16896)))))
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run408_17408)
            (Segment.append
              (checked hm run408_17920)
              (checked hm run408_18432)))
          (Segment.append
            (checked hm run408_18944)
            (Segment.append
              (checked hm run408_19456)
              (checked hm run408_19968))))
        (Segment.append
          (Segment.append
            (checked hm run408_20480)
            (Segment.append
              (checked hm run408_20992)
              (checked hm run408_21504)))
          (Segment.append
            (checked hm run408_22016)
            (Segment.append
              (checked hm run408_22528)
              (checked hm run408_23040)))))))
  exact close (by decide) (empty row408 6395203 512) loop (by decide) hk

private theorem cover432 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row432, t.Hit k := by
  have hm : divides 6193963 row432 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (Segment.append
          (checked hm run432_0)
          (checked hm run432_512))
        (Segment.append
          (checked hm run432_1024)
          (checked hm run432_1536)))
      (Segment.append
        (Segment.append
          (checked hm run432_2048)
          (checked hm run432_2560))
        (Segment.append
          (checked hm run432_3072)
          (Segment.append
            (checked hm run432_3584)
            (checked hm run432_4096)))))
    (Segment.append
      (Segment.append
        (Segment.append
          (checked hm run432_4608)
          (checked hm run432_5120))
        (Segment.append
          (checked hm run432_5632)
          (checked hm run432_6144)))
      (Segment.append
        (Segment.append
          (checked hm run432_6656)
          (checked hm run432_7168))
        (Segment.append
          (checked hm run432_7680)
          (Segment.append
            (checked hm run432_8192)
            (checked hm run432_8704))))))
  exact close (by decide) (empty row432 6193963 512) loop (by decide) hk

private theorem cover435 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row435, t.Hit k := by
  have hm : divides 187183 row435 = true := by decide +kernel
  have loop := (checked hm run435_0)
  exact close (by decide) (empty row435 187183 512) loop (by decide) hk

private theorem cover438 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row438, t.Hit k := by
  have hm : divides 3703339 row438 = true := by decide +kernel
  have loop := (checked hm run438_0)
  exact close (by decide) (empty row438 3703339 512) loop (by decide) hk

private theorem cover462 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row462, t.Hit k := by
  have hm : divides 5763691 row462 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (checked hm run462_0)
      (Segment.append
        (checked hm run462_512)
        (checked hm run462_1024)))
    (Segment.append
      (Segment.append
        (checked hm run462_1536)
        (checked hm run462_2048))
      (Segment.append
        (checked hm run462_2560)
        (checked hm run462_3072))))
  exact close (by decide) (empty row462 5763691 512) loop (by decide) hk

private theorem cover465 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row465, t.Hit k := by
  have hm : divides 3099403 row465 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (checked hm run465_0)
        (Segment.append
          (checked hm run465_512)
          (checked hm run465_1024)))
      (Segment.append
        (Segment.append
          (checked hm run465_1536)
          (checked hm run465_2048))
        (Segment.append
          (checked hm run465_2560)
          (checked hm run465_3072))))
    (Segment.append
      (Segment.append
        (checked hm run465_3584)
        (Segment.append
          (checked hm run465_4096)
          (checked hm run465_4608)))
      (Segment.append
        (Segment.append
          (checked hm run465_5120)
          (checked hm run465_5632))
        (Segment.append
          (checked hm run465_6144)
          (checked hm run465_6656)))))
  exact close (by decide) (empty row465 3099403 512) loop (by decide) hk

private theorem cover468 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row468, t.Hit k := by
  have hm : divides 5899627 row468 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run468_0)
                (checked hm run468_512))
              (Segment.append
                (checked hm run468_1024)
                (Segment.append
                  (checked hm run468_1536)
                  (checked hm run468_2048))))
            (Segment.append
              (Segment.append
                (checked hm run468_2560)
                (checked hm run468_3072))
              (Segment.append
                (checked hm run468_3584)
                (Segment.append
                  (checked hm run468_4096)
                  (checked hm run468_4608)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run468_5120)
                (checked hm run468_5632))
              (Segment.append
                (checked hm run468_6144)
                (Segment.append
                  (checked hm run468_6656)
                  (checked hm run468_7168))))
            (Segment.append
              (Segment.append
                (checked hm run468_7680)
                (checked hm run468_8192))
              (Segment.append
                (checked hm run468_8704)
                (Segment.append
                  (checked hm run468_9216)
                  (checked hm run468_9728))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run468_10240)
                (checked hm run468_10752))
              (Segment.append
                (checked hm run468_11264)
                (Segment.append
                  (checked hm run468_11776)
                  (checked hm run468_12288))))
            (Segment.append
              (Segment.append
                (checked hm run468_12800)
                (checked hm run468_13312))
              (Segment.append
                (checked hm run468_13824)
                (Segment.append
                  (checked hm run468_14336)
                  (checked hm run468_14848)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run468_15360)
                (checked hm run468_15872))
              (Segment.append
                (checked hm run468_16384)
                (Segment.append
                  (checked hm run468_16896)
                  (checked hm run468_17408))))
            (Segment.append
              (Segment.append
                (checked hm run468_17920)
                (checked hm run468_18432))
              (Segment.append
                (checked hm run468_18944)
                (Segment.append
                  (checked hm run468_19456)
                  (checked hm run468_19968)))))))
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run468_20480)
                (checked hm run468_20992))
              (Segment.append
                (checked hm run468_21504)
                (Segment.append
                  (checked hm run468_22016)
                  (checked hm run468_22528))))
            (Segment.append
              (Segment.append
                (checked hm run468_23040)
                (checked hm run468_23552))
              (Segment.append
                (checked hm run468_24064)
                (Segment.append
                  (checked hm run468_24576)
                  (checked hm run468_25088)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run468_25600)
                (checked hm run468_26112))
              (Segment.append
                (checked hm run468_26624)
                (Segment.append
                  (checked hm run468_27136)
                  (checked hm run468_27648))))
            (Segment.append
              (Segment.append
                (checked hm run468_28160)
                (checked hm run468_28672))
              (Segment.append
                (checked hm run468_29184)
                (Segment.append
                  (checked hm run468_29696)
                  (checked hm run468_30208))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run468_30720)
                (checked hm run468_31232))
              (Segment.append
                (checked hm run468_31744)
                (Segment.append
                  (checked hm run468_32256)
                  (checked hm run468_32768))))
            (Segment.append
              (Segment.append
                (checked hm run468_33280)
                (checked hm run468_33792))
              (Segment.append
                (checked hm run468_34304)
                (Segment.append
                  (checked hm run468_34816)
                  (checked hm run468_35328)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run468_35840)
                (checked hm run468_36352))
              (Segment.append
                (checked hm run468_36864)
                (Segment.append
                  (checked hm run468_37376)
                  (checked hm run468_37888))))
            (Segment.append
              (Segment.append
                (checked hm run468_38400)
                (checked hm run468_38912))
              (Segment.append
                (checked hm run468_39424)
                (Segment.append
                  (checked hm run468_39936)
                  (checked hm run468_40448))))))))
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run468_40960)
                (checked hm run468_41472))
              (Segment.append
                (checked hm run468_41984)
                (Segment.append
                  (checked hm run468_42496)
                  (checked hm run468_43008))))
            (Segment.append
              (Segment.append
                (checked hm run468_43520)
                (checked hm run468_44032))
              (Segment.append
                (checked hm run468_44544)
                (Segment.append
                  (checked hm run468_45056)
                  (checked hm run468_45568)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run468_46080)
                (checked hm run468_46592))
              (Segment.append
                (checked hm run468_47104)
                (Segment.append
                  (checked hm run468_47616)
                  (checked hm run468_48128))))
            (Segment.append
              (Segment.append
                (checked hm run468_48640)
                (checked hm run468_49152))
              (Segment.append
                (checked hm run468_49664)
                (Segment.append
                  (checked hm run468_50176)
                  (checked hm run468_50688))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run468_51200)
                (checked hm run468_51712))
              (Segment.append
                (checked hm run468_52224)
                (Segment.append
                  (checked hm run468_52736)
                  (checked hm run468_53248))))
            (Segment.append
              (Segment.append
                (checked hm run468_53760)
                (checked hm run468_54272))
              (Segment.append
                (checked hm run468_54784)
                (Segment.append
                  (checked hm run468_55296)
                  (checked hm run468_55808)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run468_56320)
                (checked hm run468_56832))
              (Segment.append
                (checked hm run468_57344)
                (Segment.append
                  (checked hm run468_57856)
                  (checked hm run468_58368))))
            (Segment.append
              (Segment.append
                (checked hm run468_58880)
                (checked hm run468_59392))
              (Segment.append
                (checked hm run468_59904)
                (Segment.append
                  (checked hm run468_60416)
                  (checked hm run468_60928)))))))
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run468_61440)
                (checked hm run468_61952))
              (Segment.append
                (checked hm run468_62464)
                (Segment.append
                  (checked hm run468_62976)
                  (checked hm run468_63488))))
            (Segment.append
              (Segment.append
                (checked hm run468_64000)
                (checked hm run468_64512))
              (Segment.append
                (checked hm run468_65024)
                (Segment.append
                  (checked hm run468_65536)
                  (checked hm run468_66048)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run468_66560)
                (checked hm run468_67072))
              (Segment.append
                (checked hm run468_67584)
                (Segment.append
                  (checked hm run468_68096)
                  (checked hm run468_68608))))
            (Segment.append
              (Segment.append
                (checked hm run468_69120)
                (checked hm run468_69632))
              (Segment.append
                (checked hm run468_70144)
                (Segment.append
                  (checked hm run468_70656)
                  (checked hm run468_71168))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run468_71680)
                (checked hm run468_72192))
              (Segment.append
                (checked hm run468_72704)
                (Segment.append
                  (checked hm run468_73216)
                  (checked hm run468_73728))))
            (Segment.append
              (Segment.append
                (checked hm run468_74240)
                (checked hm run468_74752))
              (Segment.append
                (checked hm run468_75264)
                (Segment.append
                  (checked hm run468_75776)
                  (checked hm run468_76288)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run468_76800)
                (checked hm run468_77312))
              (Segment.append
                (checked hm run468_77824)
                (Segment.append
                  (checked hm run468_78336)
                  (checked hm run468_78848))))
            (Segment.append
              (Segment.append
                (checked hm run468_79360)
                (Segment.append
                  (checked hm run468_79872)
                  (checked hm run468_80384)))
              (Segment.append
                (checked hm run468_80896)
                (Segment.append
                  (checked hm run468_81408)
                  (checked hm run468_81920)))))))))
  exact close (by decide) (empty row468 5899627 512) loop (by decide) hk

private theorem cover702 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row702, t.Hit k := by
  have hm : divides 5772259 row702 = true := by decide +kernel
  have loop := (checked hm run702_4)
  exact close (by decide) (checked hm run702_0) loop (by decide) hk

private theorem cover705 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row705, t.Hit k := by
  have hm : divides 6395203 row705 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run705_0)
            (checked hm run705_512))
          (Segment.append
            (checked hm run705_1024)
            (Segment.append
              (checked hm run705_1536)
              (checked hm run705_2048))))
        (Segment.append
          (Segment.append
            (checked hm run705_2560)
            (Segment.append
              (checked hm run705_3072)
              (checked hm run705_3584)))
          (Segment.append
            (checked hm run705_4096)
            (Segment.append
              (checked hm run705_4608)
              (checked hm run705_5120)))))
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run705_5632)
            (Segment.append
              (checked hm run705_6144)
              (checked hm run705_6656)))
          (Segment.append
            (checked hm run705_7168)
            (Segment.append
              (checked hm run705_7680)
              (checked hm run705_8192))))
        (Segment.append
          (Segment.append
            (checked hm run705_8704)
            (Segment.append
              (checked hm run705_9216)
              (checked hm run705_9728)))
          (Segment.append
            (checked hm run705_10240)
            (Segment.append
              (checked hm run705_10752)
              (checked hm run705_11264))))))
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run705_11776)
            (checked hm run705_12288))
          (Segment.append
            (checked hm run705_12800)
            (Segment.append
              (checked hm run705_13312)
              (checked hm run705_13824))))
        (Segment.append
          (Segment.append
            (checked hm run705_14336)
            (Segment.append
              (checked hm run705_14848)
              (checked hm run705_15360)))
          (Segment.append
            (checked hm run705_15872)
            (Segment.append
              (checked hm run705_16384)
              (checked hm run705_16896)))))
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run705_17408)
            (Segment.append
              (checked hm run705_17920)
              (checked hm run705_18432)))
          (Segment.append
            (checked hm run705_18944)
            (Segment.append
              (checked hm run705_19456)
              (checked hm run705_19968))))
        (Segment.append
          (Segment.append
            (checked hm run705_20480)
            (Segment.append
              (checked hm run705_20992)
              (checked hm run705_21504)))
          (Segment.append
            (checked hm run705_22016)
            (Segment.append
              (checked hm run705_22528)
              (checked hm run705_23040)))))))
  exact close (by decide) (empty row705 6395203 512) loop (by decide) hk

private theorem cover708 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row708, t.Hit k := by
  have hm : divides 2863171 row708 = true := by decide +kernel
  have loop := (Segment.append
    (checked hm run708_1)
    (Segment.append
      (checked hm run708_513)
      (checked hm run708_1025)))
  exact close (by decide) (checked hm run708_0) loop (by decide) hk

private theorem cover732 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row732, t.Hit k := by
  have hm : divides 187183 row732 = true := by decide +kernel
  have loop := (checked hm run732_0)
  exact close (by decide) (empty row732 187183 512) loop (by decide) hk

private theorem cover735 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row735, t.Hit k := by
  have hm : divides 3703339 row735 = true := by decide +kernel
  have loop := (checked hm run735_0)
  exact close (by decide) (empty row735 3703339 512) loop (by decide) hk

private theorem cover738 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row738, t.Hit k := by
  have hm : divides 6193963 row738 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (Segment.append
          (checked hm run738_0)
          (checked hm run738_512))
        (Segment.append
          (checked hm run738_1024)
          (checked hm run738_1536)))
      (Segment.append
        (Segment.append
          (checked hm run738_2048)
          (checked hm run738_2560))
        (Segment.append
          (checked hm run738_3072)
          (Segment.append
            (checked hm run738_3584)
            (checked hm run738_4096)))))
    (Segment.append
      (Segment.append
        (Segment.append
          (checked hm run738_4608)
          (checked hm run738_5120))
        (Segment.append
          (checked hm run738_5632)
          (checked hm run738_6144)))
      (Segment.append
        (Segment.append
          (checked hm run738_6656)
          (checked hm run738_7168))
        (Segment.append
          (checked hm run738_7680)
          (Segment.append
            (checked hm run738_8192)
            (checked hm run738_8704))))))
  exact close (by decide) (empty row738 6193963 512) loop (by decide) hk

private theorem cover762 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row762, t.Hit k := by
  have hm : divides 3099403 row762 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (checked hm run762_0)
        (Segment.append
          (checked hm run762_512)
          (checked hm run762_1024)))
      (Segment.append
        (Segment.append
          (checked hm run762_1536)
          (checked hm run762_2048))
        (Segment.append
          (checked hm run762_2560)
          (checked hm run762_3072))))
    (Segment.append
      (Segment.append
        (checked hm run762_3584)
        (Segment.append
          (checked hm run762_4096)
          (checked hm run762_4608)))
      (Segment.append
        (Segment.append
          (checked hm run762_5120)
          (checked hm run762_5632))
        (Segment.append
          (checked hm run762_6144)
          (checked hm run762_6656)))))
  exact close (by decide) (empty row762 3099403 512) loop (by decide) hk

private theorem cover765 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row765, t.Hit k := by
  have hm : divides 5899627 row765 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run765_0)
                (checked hm run765_512))
              (Segment.append
                (checked hm run765_1024)
                (Segment.append
                  (checked hm run765_1536)
                  (checked hm run765_2048))))
            (Segment.append
              (Segment.append
                (checked hm run765_2560)
                (checked hm run765_3072))
              (Segment.append
                (checked hm run765_3584)
                (Segment.append
                  (checked hm run765_4096)
                  (checked hm run765_4608)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run765_5120)
                (checked hm run765_5632))
              (Segment.append
                (checked hm run765_6144)
                (Segment.append
                  (checked hm run765_6656)
                  (checked hm run765_7168))))
            (Segment.append
              (Segment.append
                (checked hm run765_7680)
                (checked hm run765_8192))
              (Segment.append
                (checked hm run765_8704)
                (Segment.append
                  (checked hm run765_9216)
                  (checked hm run765_9728))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run765_10240)
                (checked hm run765_10752))
              (Segment.append
                (checked hm run765_11264)
                (Segment.append
                  (checked hm run765_11776)
                  (checked hm run765_12288))))
            (Segment.append
              (Segment.append
                (checked hm run765_12800)
                (checked hm run765_13312))
              (Segment.append
                (checked hm run765_13824)
                (Segment.append
                  (checked hm run765_14336)
                  (checked hm run765_14848)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run765_15360)
                (checked hm run765_15872))
              (Segment.append
                (checked hm run765_16384)
                (Segment.append
                  (checked hm run765_16896)
                  (checked hm run765_17408))))
            (Segment.append
              (Segment.append
                (checked hm run765_17920)
                (checked hm run765_18432))
              (Segment.append
                (checked hm run765_18944)
                (Segment.append
                  (checked hm run765_19456)
                  (checked hm run765_19968)))))))
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run765_20480)
                (checked hm run765_20992))
              (Segment.append
                (checked hm run765_21504)
                (Segment.append
                  (checked hm run765_22016)
                  (checked hm run765_22528))))
            (Segment.append
              (Segment.append
                (checked hm run765_23040)
                (checked hm run765_23552))
              (Segment.append
                (checked hm run765_24064)
                (Segment.append
                  (checked hm run765_24576)
                  (checked hm run765_25088)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run765_25600)
                (checked hm run765_26112))
              (Segment.append
                (checked hm run765_26624)
                (Segment.append
                  (checked hm run765_27136)
                  (checked hm run765_27648))))
            (Segment.append
              (Segment.append
                (checked hm run765_28160)
                (checked hm run765_28672))
              (Segment.append
                (checked hm run765_29184)
                (Segment.append
                  (checked hm run765_29696)
                  (checked hm run765_30208))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run765_30720)
                (checked hm run765_31232))
              (Segment.append
                (checked hm run765_31744)
                (Segment.append
                  (checked hm run765_32256)
                  (checked hm run765_32768))))
            (Segment.append
              (Segment.append
                (checked hm run765_33280)
                (checked hm run765_33792))
              (Segment.append
                (checked hm run765_34304)
                (Segment.append
                  (checked hm run765_34816)
                  (checked hm run765_35328)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run765_35840)
                (checked hm run765_36352))
              (Segment.append
                (checked hm run765_36864)
                (Segment.append
                  (checked hm run765_37376)
                  (checked hm run765_37888))))
            (Segment.append
              (Segment.append
                (checked hm run765_38400)
                (checked hm run765_38912))
              (Segment.append
                (checked hm run765_39424)
                (Segment.append
                  (checked hm run765_39936)
                  (checked hm run765_40448))))))))
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run765_40960)
                (checked hm run765_41472))
              (Segment.append
                (checked hm run765_41984)
                (Segment.append
                  (checked hm run765_42496)
                  (checked hm run765_43008))))
            (Segment.append
              (Segment.append
                (checked hm run765_43520)
                (checked hm run765_44032))
              (Segment.append
                (checked hm run765_44544)
                (Segment.append
                  (checked hm run765_45056)
                  (checked hm run765_45568)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run765_46080)
                (checked hm run765_46592))
              (Segment.append
                (checked hm run765_47104)
                (Segment.append
                  (checked hm run765_47616)
                  (checked hm run765_48128))))
            (Segment.append
              (Segment.append
                (checked hm run765_48640)
                (checked hm run765_49152))
              (Segment.append
                (checked hm run765_49664)
                (Segment.append
                  (checked hm run765_50176)
                  (checked hm run765_50688))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run765_51200)
                (checked hm run765_51712))
              (Segment.append
                (checked hm run765_52224)
                (Segment.append
                  (checked hm run765_52736)
                  (checked hm run765_53248))))
            (Segment.append
              (Segment.append
                (checked hm run765_53760)
                (checked hm run765_54272))
              (Segment.append
                (checked hm run765_54784)
                (Segment.append
                  (checked hm run765_55296)
                  (checked hm run765_55808)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run765_56320)
                (checked hm run765_56832))
              (Segment.append
                (checked hm run765_57344)
                (Segment.append
                  (checked hm run765_57856)
                  (checked hm run765_58368))))
            (Segment.append
              (Segment.append
                (checked hm run765_58880)
                (checked hm run765_59392))
              (Segment.append
                (checked hm run765_59904)
                (Segment.append
                  (checked hm run765_60416)
                  (checked hm run765_60928)))))))
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run765_61440)
                (checked hm run765_61952))
              (Segment.append
                (checked hm run765_62464)
                (Segment.append
                  (checked hm run765_62976)
                  (checked hm run765_63488))))
            (Segment.append
              (Segment.append
                (checked hm run765_64000)
                (checked hm run765_64512))
              (Segment.append
                (checked hm run765_65024)
                (Segment.append
                  (checked hm run765_65536)
                  (checked hm run765_66048)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run765_66560)
                (checked hm run765_67072))
              (Segment.append
                (checked hm run765_67584)
                (Segment.append
                  (checked hm run765_68096)
                  (checked hm run765_68608))))
            (Segment.append
              (Segment.append
                (checked hm run765_69120)
                (checked hm run765_69632))
              (Segment.append
                (checked hm run765_70144)
                (Segment.append
                  (checked hm run765_70656)
                  (checked hm run765_71168))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run765_71680)
                (checked hm run765_72192))
              (Segment.append
                (checked hm run765_72704)
                (Segment.append
                  (checked hm run765_73216)
                  (checked hm run765_73728))))
            (Segment.append
              (Segment.append
                (checked hm run765_74240)
                (checked hm run765_74752))
              (Segment.append
                (checked hm run765_75264)
                (Segment.append
                  (checked hm run765_75776)
                  (checked hm run765_76288)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run765_76800)
                (checked hm run765_77312))
              (Segment.append
                (checked hm run765_77824)
                (Segment.append
                  (checked hm run765_78336)
                  (checked hm run765_78848))))
            (Segment.append
              (Segment.append
                (checked hm run765_79360)
                (Segment.append
                  (checked hm run765_79872)
                  (checked hm run765_80384)))
              (Segment.append
                (checked hm run765_80896)
                (Segment.append
                  (checked hm run765_81408)
                  (checked hm run765_81920)))))))))
  exact close (by decide) (empty row765 5899627 512) loop (by decide) hk

private theorem cover768 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row768, t.Hit k := by
  have hm : divides 5763691 row768 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (checked hm run768_0)
      (Segment.append
        (checked hm run768_512)
        (checked hm run768_1024)))
    (Segment.append
      (Segment.append
        (checked hm run768_1536)
        (checked hm run768_2048))
      (Segment.append
        (checked hm run768_2560)
        (checked hm run768_3072))))
  exact close (by decide) (empty row768 5763691 512) loop (by decide) hk

private theorem cover201 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row201, t.Hit k := by
  have hm : divides 2863171 row201 = true := by decide +kernel
  have loop := (Segment.append
    (checked hm run201_1)
    (Segment.append
      (checked hm run201_513)
      (checked hm run201_1025)))
  exact close (by decide) (checked hm run201_0) loop (by decide) hk

private theorem cover204 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row204, t.Hit k := by
  have hm : divides 6395203 row204 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run204_0)
            (checked hm run204_512))
          (Segment.append
            (checked hm run204_1024)
            (Segment.append
              (checked hm run204_1536)
              (checked hm run204_2048))))
        (Segment.append
          (Segment.append
            (checked hm run204_2560)
            (Segment.append
              (checked hm run204_3072)
              (checked hm run204_3584)))
          (Segment.append
            (checked hm run204_4096)
            (Segment.append
              (checked hm run204_4608)
              (checked hm run204_5120)))))
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run204_5632)
            (Segment.append
              (checked hm run204_6144)
              (checked hm run204_6656)))
          (Segment.append
            (checked hm run204_7168)
            (Segment.append
              (checked hm run204_7680)
              (checked hm run204_8192))))
        (Segment.append
          (Segment.append
            (checked hm run204_8704)
            (Segment.append
              (checked hm run204_9216)
              (checked hm run204_9728)))
          (Segment.append
            (checked hm run204_10240)
            (Segment.append
              (checked hm run204_10752)
              (checked hm run204_11264))))))
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run204_11776)
            (checked hm run204_12288))
          (Segment.append
            (checked hm run204_12800)
            (Segment.append
              (checked hm run204_13312)
              (checked hm run204_13824))))
        (Segment.append
          (Segment.append
            (checked hm run204_14336)
            (Segment.append
              (checked hm run204_14848)
              (checked hm run204_15360)))
          (Segment.append
            (checked hm run204_15872)
            (Segment.append
              (checked hm run204_16384)
              (checked hm run204_16896)))))
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run204_17408)
            (Segment.append
              (checked hm run204_17920)
              (checked hm run204_18432)))
          (Segment.append
            (checked hm run204_18944)
            (Segment.append
              (checked hm run204_19456)
              (checked hm run204_19968))))
        (Segment.append
          (Segment.append
            (checked hm run204_20480)
            (Segment.append
              (checked hm run204_20992)
              (checked hm run204_21504)))
          (Segment.append
            (checked hm run204_22016)
            (Segment.append
              (checked hm run204_22528)
              (checked hm run204_23040)))))))
  exact close (by decide) (empty row204 6395203 512) loop (by decide) hk

private theorem cover207 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row207, t.Hit k := by
  have hm : divides 5772259 row207 = true := by decide +kernel
  have loop := (checked hm run207_4)
  exact close (by decide) (checked hm run207_0) loop (by decide) hk

private theorem cover231 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row231, t.Hit k := by
  have hm : divides 5763691 row231 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (checked hm run231_0)
      (Segment.append
        (checked hm run231_512)
        (checked hm run231_1024)))
    (Segment.append
      (Segment.append
        (checked hm run231_1536)
        (checked hm run231_2048))
      (Segment.append
        (checked hm run231_2560)
        (checked hm run231_3072))))
  exact close (by decide) (empty row231 5763691 512) loop (by decide) hk

private theorem cover234 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row234, t.Hit k := by
  have hm : divides 5899627 row234 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run234_0)
                (checked hm run234_512))
              (Segment.append
                (checked hm run234_1024)
                (Segment.append
                  (checked hm run234_1536)
                  (checked hm run234_2048))))
            (Segment.append
              (Segment.append
                (checked hm run234_2560)
                (checked hm run234_3072))
              (Segment.append
                (checked hm run234_3584)
                (Segment.append
                  (checked hm run234_4096)
                  (checked hm run234_4608)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run234_5120)
                (checked hm run234_5632))
              (Segment.append
                (checked hm run234_6144)
                (Segment.append
                  (checked hm run234_6656)
                  (checked hm run234_7168))))
            (Segment.append
              (Segment.append
                (checked hm run234_7680)
                (checked hm run234_8192))
              (Segment.append
                (checked hm run234_8704)
                (Segment.append
                  (checked hm run234_9216)
                  (checked hm run234_9728))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run234_10240)
                (checked hm run234_10752))
              (Segment.append
                (checked hm run234_11264)
                (Segment.append
                  (checked hm run234_11776)
                  (checked hm run234_12288))))
            (Segment.append
              (Segment.append
                (checked hm run234_12800)
                (checked hm run234_13312))
              (Segment.append
                (checked hm run234_13824)
                (Segment.append
                  (checked hm run234_14336)
                  (checked hm run234_14848)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run234_15360)
                (checked hm run234_15872))
              (Segment.append
                (checked hm run234_16384)
                (Segment.append
                  (checked hm run234_16896)
                  (checked hm run234_17408))))
            (Segment.append
              (Segment.append
                (checked hm run234_17920)
                (checked hm run234_18432))
              (Segment.append
                (checked hm run234_18944)
                (Segment.append
                  (checked hm run234_19456)
                  (checked hm run234_19968)))))))
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run234_20480)
                (checked hm run234_20992))
              (Segment.append
                (checked hm run234_21504)
                (Segment.append
                  (checked hm run234_22016)
                  (checked hm run234_22528))))
            (Segment.append
              (Segment.append
                (checked hm run234_23040)
                (checked hm run234_23552))
              (Segment.append
                (checked hm run234_24064)
                (Segment.append
                  (checked hm run234_24576)
                  (checked hm run234_25088)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run234_25600)
                (checked hm run234_26112))
              (Segment.append
                (checked hm run234_26624)
                (Segment.append
                  (checked hm run234_27136)
                  (checked hm run234_27648))))
            (Segment.append
              (Segment.append
                (checked hm run234_28160)
                (checked hm run234_28672))
              (Segment.append
                (checked hm run234_29184)
                (Segment.append
                  (checked hm run234_29696)
                  (checked hm run234_30208))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run234_30720)
                (checked hm run234_31232))
              (Segment.append
                (checked hm run234_31744)
                (Segment.append
                  (checked hm run234_32256)
                  (checked hm run234_32768))))
            (Segment.append
              (Segment.append
                (checked hm run234_33280)
                (checked hm run234_33792))
              (Segment.append
                (checked hm run234_34304)
                (Segment.append
                  (checked hm run234_34816)
                  (checked hm run234_35328)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run234_35840)
                (checked hm run234_36352))
              (Segment.append
                (checked hm run234_36864)
                (Segment.append
                  (checked hm run234_37376)
                  (checked hm run234_37888))))
            (Segment.append
              (Segment.append
                (checked hm run234_38400)
                (checked hm run234_38912))
              (Segment.append
                (checked hm run234_39424)
                (Segment.append
                  (checked hm run234_39936)
                  (checked hm run234_40448))))))))
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run234_40960)
                (checked hm run234_41472))
              (Segment.append
                (checked hm run234_41984)
                (Segment.append
                  (checked hm run234_42496)
                  (checked hm run234_43008))))
            (Segment.append
              (Segment.append
                (checked hm run234_43520)
                (checked hm run234_44032))
              (Segment.append
                (checked hm run234_44544)
                (Segment.append
                  (checked hm run234_45056)
                  (checked hm run234_45568)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run234_46080)
                (checked hm run234_46592))
              (Segment.append
                (checked hm run234_47104)
                (Segment.append
                  (checked hm run234_47616)
                  (checked hm run234_48128))))
            (Segment.append
              (Segment.append
                (checked hm run234_48640)
                (checked hm run234_49152))
              (Segment.append
                (checked hm run234_49664)
                (Segment.append
                  (checked hm run234_50176)
                  (checked hm run234_50688))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run234_51200)
                (checked hm run234_51712))
              (Segment.append
                (checked hm run234_52224)
                (Segment.append
                  (checked hm run234_52736)
                  (checked hm run234_53248))))
            (Segment.append
              (Segment.append
                (checked hm run234_53760)
                (checked hm run234_54272))
              (Segment.append
                (checked hm run234_54784)
                (Segment.append
                  (checked hm run234_55296)
                  (checked hm run234_55808)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run234_56320)
                (checked hm run234_56832))
              (Segment.append
                (checked hm run234_57344)
                (Segment.append
                  (checked hm run234_57856)
                  (checked hm run234_58368))))
            (Segment.append
              (Segment.append
                (checked hm run234_58880)
                (checked hm run234_59392))
              (Segment.append
                (checked hm run234_59904)
                (Segment.append
                  (checked hm run234_60416)
                  (checked hm run234_60928)))))))
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run234_61440)
                (checked hm run234_61952))
              (Segment.append
                (checked hm run234_62464)
                (Segment.append
                  (checked hm run234_62976)
                  (checked hm run234_63488))))
            (Segment.append
              (Segment.append
                (checked hm run234_64000)
                (checked hm run234_64512))
              (Segment.append
                (checked hm run234_65024)
                (Segment.append
                  (checked hm run234_65536)
                  (checked hm run234_66048)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run234_66560)
                (checked hm run234_67072))
              (Segment.append
                (checked hm run234_67584)
                (Segment.append
                  (checked hm run234_68096)
                  (checked hm run234_68608))))
            (Segment.append
              (Segment.append
                (checked hm run234_69120)
                (checked hm run234_69632))
              (Segment.append
                (checked hm run234_70144)
                (Segment.append
                  (checked hm run234_70656)
                  (checked hm run234_71168))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run234_71680)
                (checked hm run234_72192))
              (Segment.append
                (checked hm run234_72704)
                (Segment.append
                  (checked hm run234_73216)
                  (checked hm run234_73728))))
            (Segment.append
              (Segment.append
                (checked hm run234_74240)
                (checked hm run234_74752))
              (Segment.append
                (checked hm run234_75264)
                (Segment.append
                  (checked hm run234_75776)
                  (checked hm run234_76288)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run234_76800)
                (checked hm run234_77312))
              (Segment.append
                (checked hm run234_77824)
                (Segment.append
                  (checked hm run234_78336)
                  (checked hm run234_78848))))
            (Segment.append
              (Segment.append
                (checked hm run234_79360)
                (Segment.append
                  (checked hm run234_79872)
                  (checked hm run234_80384)))
              (Segment.append
                (checked hm run234_80896)
                (Segment.append
                  (checked hm run234_81408)
                  (checked hm run234_81920)))))))))
  exact close (by decide) (empty row234 5899627 512) loop (by decide) hk

private theorem cover237 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row237, t.Hit k := by
  have hm : divides 3099403 row237 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (checked hm run237_0)
        (Segment.append
          (checked hm run237_512)
          (checked hm run237_1024)))
      (Segment.append
        (Segment.append
          (checked hm run237_1536)
          (checked hm run237_2048))
        (Segment.append
          (checked hm run237_2560)
          (checked hm run237_3072))))
    (Segment.append
      (Segment.append
        (checked hm run237_3584)
        (Segment.append
          (checked hm run237_4096)
          (checked hm run237_4608)))
      (Segment.append
        (Segment.append
          (checked hm run237_5120)
          (checked hm run237_5632))
        (Segment.append
          (checked hm run237_6144)
          (checked hm run237_6656)))))
  exact close (by decide) (empty row237 3099403 512) loop (by decide) hk

private theorem cover261 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row261, t.Hit k := by
  have hm : divides 6193963 row261 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (Segment.append
          (checked hm run261_0)
          (checked hm run261_512))
        (Segment.append
          (checked hm run261_1024)
          (checked hm run261_1536)))
      (Segment.append
        (Segment.append
          (checked hm run261_2048)
          (checked hm run261_2560))
        (Segment.append
          (checked hm run261_3072)
          (Segment.append
            (checked hm run261_3584)
            (checked hm run261_4096)))))
    (Segment.append
      (Segment.append
        (Segment.append
          (checked hm run261_4608)
          (checked hm run261_5120))
        (Segment.append
          (checked hm run261_5632)
          (checked hm run261_6144)))
      (Segment.append
        (Segment.append
          (checked hm run261_6656)
          (checked hm run261_7168))
        (Segment.append
          (checked hm run261_7680)
          (Segment.append
            (checked hm run261_8192)
            (checked hm run261_8704))))))
  exact close (by decide) (empty row261 6193963 512) loop (by decide) hk

private theorem cover264 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row264, t.Hit k := by
  have hm : divides 3703339 row264 = true := by decide +kernel
  have loop := (checked hm run264_0)
  exact close (by decide) (empty row264 3703339 512) loop (by decide) hk

private theorem cover267 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row267, t.Hit k := by
  have hm : divides 187183 row267 = true := by decide +kernel
  have loop := (checked hm run267_0)
  exact close (by decide) (empty row267 187183 512) loop (by decide) hk

private theorem cover501 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row501, t.Hit k := by
  have hm : divides 6395203 row501 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run501_0)
            (checked hm run501_512))
          (Segment.append
            (checked hm run501_1024)
            (Segment.append
              (checked hm run501_1536)
              (checked hm run501_2048))))
        (Segment.append
          (Segment.append
            (checked hm run501_2560)
            (Segment.append
              (checked hm run501_3072)
              (checked hm run501_3584)))
          (Segment.append
            (checked hm run501_4096)
            (Segment.append
              (checked hm run501_4608)
              (checked hm run501_5120)))))
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run501_5632)
            (Segment.append
              (checked hm run501_6144)
              (checked hm run501_6656)))
          (Segment.append
            (checked hm run501_7168)
            (Segment.append
              (checked hm run501_7680)
              (checked hm run501_8192))))
        (Segment.append
          (Segment.append
            (checked hm run501_8704)
            (Segment.append
              (checked hm run501_9216)
              (checked hm run501_9728)))
          (Segment.append
            (checked hm run501_10240)
            (Segment.append
              (checked hm run501_10752)
              (checked hm run501_11264))))))
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run501_11776)
            (checked hm run501_12288))
          (Segment.append
            (checked hm run501_12800)
            (Segment.append
              (checked hm run501_13312)
              (checked hm run501_13824))))
        (Segment.append
          (Segment.append
            (checked hm run501_14336)
            (Segment.append
              (checked hm run501_14848)
              (checked hm run501_15360)))
          (Segment.append
            (checked hm run501_15872)
            (Segment.append
              (checked hm run501_16384)
              (checked hm run501_16896)))))
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run501_17408)
            (Segment.append
              (checked hm run501_17920)
              (checked hm run501_18432)))
          (Segment.append
            (checked hm run501_18944)
            (Segment.append
              (checked hm run501_19456)
              (checked hm run501_19968))))
        (Segment.append
          (Segment.append
            (checked hm run501_20480)
            (Segment.append
              (checked hm run501_20992)
              (checked hm run501_21504)))
          (Segment.append
            (checked hm run501_22016)
            (Segment.append
              (checked hm run501_22528)
              (checked hm run501_23040)))))))
  exact close (by decide) (empty row501 6395203 512) loop (by decide) hk

private theorem cover504 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row504, t.Hit k := by
  have hm : divides 5772259 row504 = true := by decide +kernel
  have loop := (checked hm run504_4)
  exact close (by decide) (checked hm run504_0) loop (by decide) hk

private theorem cover507 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row507, t.Hit k := by
  have hm : divides 2863171 row507 = true := by decide +kernel
  have loop := (Segment.append
    (checked hm run507_1)
    (Segment.append
      (checked hm run507_513)
      (checked hm run507_1025)))
  exact close (by decide) (checked hm run507_0) loop (by decide) hk

private theorem cover531 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row531, t.Hit k := by
  have hm : divides 5899627 row531 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run531_0)
                (checked hm run531_512))
              (Segment.append
                (checked hm run531_1024)
                (Segment.append
                  (checked hm run531_1536)
                  (checked hm run531_2048))))
            (Segment.append
              (Segment.append
                (checked hm run531_2560)
                (checked hm run531_3072))
              (Segment.append
                (checked hm run531_3584)
                (Segment.append
                  (checked hm run531_4096)
                  (checked hm run531_4608)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run531_5120)
                (checked hm run531_5632))
              (Segment.append
                (checked hm run531_6144)
                (Segment.append
                  (checked hm run531_6656)
                  (checked hm run531_7168))))
            (Segment.append
              (Segment.append
                (checked hm run531_7680)
                (checked hm run531_8192))
              (Segment.append
                (checked hm run531_8704)
                (Segment.append
                  (checked hm run531_9216)
                  (checked hm run531_9728))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run531_10240)
                (checked hm run531_10752))
              (Segment.append
                (checked hm run531_11264)
                (Segment.append
                  (checked hm run531_11776)
                  (checked hm run531_12288))))
            (Segment.append
              (Segment.append
                (checked hm run531_12800)
                (checked hm run531_13312))
              (Segment.append
                (checked hm run531_13824)
                (Segment.append
                  (checked hm run531_14336)
                  (checked hm run531_14848)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run531_15360)
                (checked hm run531_15872))
              (Segment.append
                (checked hm run531_16384)
                (Segment.append
                  (checked hm run531_16896)
                  (checked hm run531_17408))))
            (Segment.append
              (Segment.append
                (checked hm run531_17920)
                (checked hm run531_18432))
              (Segment.append
                (checked hm run531_18944)
                (Segment.append
                  (checked hm run531_19456)
                  (checked hm run531_19968)))))))
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run531_20480)
                (checked hm run531_20992))
              (Segment.append
                (checked hm run531_21504)
                (Segment.append
                  (checked hm run531_22016)
                  (checked hm run531_22528))))
            (Segment.append
              (Segment.append
                (checked hm run531_23040)
                (checked hm run531_23552))
              (Segment.append
                (checked hm run531_24064)
                (Segment.append
                  (checked hm run531_24576)
                  (checked hm run531_25088)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run531_25600)
                (checked hm run531_26112))
              (Segment.append
                (checked hm run531_26624)
                (Segment.append
                  (checked hm run531_27136)
                  (checked hm run531_27648))))
            (Segment.append
              (Segment.append
                (checked hm run531_28160)
                (checked hm run531_28672))
              (Segment.append
                (checked hm run531_29184)
                (Segment.append
                  (checked hm run531_29696)
                  (checked hm run531_30208))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run531_30720)
                (checked hm run531_31232))
              (Segment.append
                (checked hm run531_31744)
                (Segment.append
                  (checked hm run531_32256)
                  (checked hm run531_32768))))
            (Segment.append
              (Segment.append
                (checked hm run531_33280)
                (checked hm run531_33792))
              (Segment.append
                (checked hm run531_34304)
                (Segment.append
                  (checked hm run531_34816)
                  (checked hm run531_35328)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run531_35840)
                (checked hm run531_36352))
              (Segment.append
                (checked hm run531_36864)
                (Segment.append
                  (checked hm run531_37376)
                  (checked hm run531_37888))))
            (Segment.append
              (Segment.append
                (checked hm run531_38400)
                (checked hm run531_38912))
              (Segment.append
                (checked hm run531_39424)
                (Segment.append
                  (checked hm run531_39936)
                  (checked hm run531_40448))))))))
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run531_40960)
                (checked hm run531_41472))
              (Segment.append
                (checked hm run531_41984)
                (Segment.append
                  (checked hm run531_42496)
                  (checked hm run531_43008))))
            (Segment.append
              (Segment.append
                (checked hm run531_43520)
                (checked hm run531_44032))
              (Segment.append
                (checked hm run531_44544)
                (Segment.append
                  (checked hm run531_45056)
                  (checked hm run531_45568)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run531_46080)
                (checked hm run531_46592))
              (Segment.append
                (checked hm run531_47104)
                (Segment.append
                  (checked hm run531_47616)
                  (checked hm run531_48128))))
            (Segment.append
              (Segment.append
                (checked hm run531_48640)
                (checked hm run531_49152))
              (Segment.append
                (checked hm run531_49664)
                (Segment.append
                  (checked hm run531_50176)
                  (checked hm run531_50688))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run531_51200)
                (checked hm run531_51712))
              (Segment.append
                (checked hm run531_52224)
                (Segment.append
                  (checked hm run531_52736)
                  (checked hm run531_53248))))
            (Segment.append
              (Segment.append
                (checked hm run531_53760)
                (checked hm run531_54272))
              (Segment.append
                (checked hm run531_54784)
                (Segment.append
                  (checked hm run531_55296)
                  (checked hm run531_55808)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run531_56320)
                (checked hm run531_56832))
              (Segment.append
                (checked hm run531_57344)
                (Segment.append
                  (checked hm run531_57856)
                  (checked hm run531_58368))))
            (Segment.append
              (Segment.append
                (checked hm run531_58880)
                (checked hm run531_59392))
              (Segment.append
                (checked hm run531_59904)
                (Segment.append
                  (checked hm run531_60416)
                  (checked hm run531_60928)))))))
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run531_61440)
                (checked hm run531_61952))
              (Segment.append
                (checked hm run531_62464)
                (Segment.append
                  (checked hm run531_62976)
                  (checked hm run531_63488))))
            (Segment.append
              (Segment.append
                (checked hm run531_64000)
                (checked hm run531_64512))
              (Segment.append
                (checked hm run531_65024)
                (Segment.append
                  (checked hm run531_65536)
                  (checked hm run531_66048)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run531_66560)
                (checked hm run531_67072))
              (Segment.append
                (checked hm run531_67584)
                (Segment.append
                  (checked hm run531_68096)
                  (checked hm run531_68608))))
            (Segment.append
              (Segment.append
                (checked hm run531_69120)
                (checked hm run531_69632))
              (Segment.append
                (checked hm run531_70144)
                (Segment.append
                  (checked hm run531_70656)
                  (checked hm run531_71168))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run531_71680)
                (checked hm run531_72192))
              (Segment.append
                (checked hm run531_72704)
                (Segment.append
                  (checked hm run531_73216)
                  (checked hm run531_73728))))
            (Segment.append
              (Segment.append
                (checked hm run531_74240)
                (checked hm run531_74752))
              (Segment.append
                (checked hm run531_75264)
                (Segment.append
                  (checked hm run531_75776)
                  (checked hm run531_76288)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run531_76800)
                (checked hm run531_77312))
              (Segment.append
                (checked hm run531_77824)
                (Segment.append
                  (checked hm run531_78336)
                  (checked hm run531_78848))))
            (Segment.append
              (Segment.append
                (checked hm run531_79360)
                (Segment.append
                  (checked hm run531_79872)
                  (checked hm run531_80384)))
              (Segment.append
                (checked hm run531_80896)
                (Segment.append
                  (checked hm run531_81408)
                  (checked hm run531_81920)))))))))
  exact close (by decide) (empty row531 5899627 512) loop (by decide) hk

private theorem cover534 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row534, t.Hit k := by
  have hm : divides 3099403 row534 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (checked hm run534_0)
        (Segment.append
          (checked hm run534_512)
          (checked hm run534_1024)))
      (Segment.append
        (Segment.append
          (checked hm run534_1536)
          (checked hm run534_2048))
        (Segment.append
          (checked hm run534_2560)
          (checked hm run534_3072))))
    (Segment.append
      (Segment.append
        (checked hm run534_3584)
        (Segment.append
          (checked hm run534_4096)
          (checked hm run534_4608)))
      (Segment.append
        (Segment.append
          (checked hm run534_5120)
          (checked hm run534_5632))
        (Segment.append
          (checked hm run534_6144)
          (checked hm run534_6656)))))
  exact close (by decide) (empty row534 3099403 512) loop (by decide) hk

private theorem cover537 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row537, t.Hit k := by
  have hm : divides 5763691 row537 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (checked hm run537_0)
      (Segment.append
        (checked hm run537_512)
        (checked hm run537_1024)))
    (Segment.append
      (Segment.append
        (checked hm run537_1536)
        (checked hm run537_2048))
      (Segment.append
        (checked hm run537_2560)
        (checked hm run537_3072))))
  exact close (by decide) (empty row537 5763691 512) loop (by decide) hk

private theorem cover561 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row561, t.Hit k := by
  have hm : divides 3703339 row561 = true := by decide +kernel
  have loop := (checked hm run561_0)
  exact close (by decide) (empty row561 3703339 512) loop (by decide) hk

private theorem cover564 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row564, t.Hit k := by
  have hm : divides 187183 row564 = true := by decide +kernel
  have loop := (checked hm run564_0)
  exact close (by decide) (empty row564 187183 512) loop (by decide) hk

private theorem cover567 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row567, t.Hit k := by
  have hm : divides 6193963 row567 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (Segment.append
          (checked hm run567_0)
          (checked hm run567_512))
        (Segment.append
          (checked hm run567_1024)
          (checked hm run567_1536)))
      (Segment.append
        (Segment.append
          (checked hm run567_2048)
          (checked hm run567_2560))
        (Segment.append
          (checked hm run567_3072)
          (Segment.append
            (checked hm run567_3584)
            (checked hm run567_4096)))))
    (Segment.append
      (Segment.append
        (Segment.append
          (checked hm run567_4608)
          (checked hm run567_5120))
        (Segment.append
          (checked hm run567_5632)
          (checked hm run567_6144)))
      (Segment.append
        (Segment.append
          (checked hm run567_6656)
          (checked hm run567_7168))
        (Segment.append
          (checked hm run567_7680)
          (Segment.append
            (checked hm run567_8192)
            (checked hm run567_8704))))))
  exact close (by decide) (empty row567 6193963 512) loop (by decide) hk

private theorem cover801 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row801, t.Hit k := by
  have hm : divides 5772259 row801 = true := by decide +kernel
  have loop := (checked hm run801_4)
  exact close (by decide) (checked hm run801_0) loop (by decide) hk

private theorem cover804 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row804, t.Hit k := by
  have hm : divides 2863171 row804 = true := by decide +kernel
  have loop := (Segment.append
    (checked hm run804_1)
    (Segment.append
      (checked hm run804_513)
      (checked hm run804_1025)))
  exact close (by decide) (checked hm run804_0) loop (by decide) hk

private theorem cover807 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row807, t.Hit k := by
  have hm : divides 6395203 row807 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run807_0)
            (checked hm run807_512))
          (Segment.append
            (checked hm run807_1024)
            (Segment.append
              (checked hm run807_1536)
              (checked hm run807_2048))))
        (Segment.append
          (Segment.append
            (checked hm run807_2560)
            (Segment.append
              (checked hm run807_3072)
              (checked hm run807_3584)))
          (Segment.append
            (checked hm run807_4096)
            (Segment.append
              (checked hm run807_4608)
              (checked hm run807_5120)))))
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run807_5632)
            (Segment.append
              (checked hm run807_6144)
              (checked hm run807_6656)))
          (Segment.append
            (checked hm run807_7168)
            (Segment.append
              (checked hm run807_7680)
              (checked hm run807_8192))))
        (Segment.append
          (Segment.append
            (checked hm run807_8704)
            (Segment.append
              (checked hm run807_9216)
              (checked hm run807_9728)))
          (Segment.append
            (checked hm run807_10240)
            (Segment.append
              (checked hm run807_10752)
              (checked hm run807_11264))))))
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run807_11776)
            (checked hm run807_12288))
          (Segment.append
            (checked hm run807_12800)
            (Segment.append
              (checked hm run807_13312)
              (checked hm run807_13824))))
        (Segment.append
          (Segment.append
            (checked hm run807_14336)
            (Segment.append
              (checked hm run807_14848)
              (checked hm run807_15360)))
          (Segment.append
            (checked hm run807_15872)
            (Segment.append
              (checked hm run807_16384)
              (checked hm run807_16896)))))
      (Segment.append
        (Segment.append
          (Segment.append
            (checked hm run807_17408)
            (Segment.append
              (checked hm run807_17920)
              (checked hm run807_18432)))
          (Segment.append
            (checked hm run807_18944)
            (Segment.append
              (checked hm run807_19456)
              (checked hm run807_19968))))
        (Segment.append
          (Segment.append
            (checked hm run807_20480)
            (Segment.append
              (checked hm run807_20992)
              (checked hm run807_21504)))
          (Segment.append
            (checked hm run807_22016)
            (Segment.append
              (checked hm run807_22528)
              (checked hm run807_23040)))))))
  exact close (by decide) (empty row807 6395203 512) loop (by decide) hk

private theorem cover831 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row831, t.Hit k := by
  have hm : divides 3099403 row831 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (checked hm run831_0)
        (Segment.append
          (checked hm run831_512)
          (checked hm run831_1024)))
      (Segment.append
        (Segment.append
          (checked hm run831_1536)
          (checked hm run831_2048))
        (Segment.append
          (checked hm run831_2560)
          (checked hm run831_3072))))
    (Segment.append
      (Segment.append
        (checked hm run831_3584)
        (Segment.append
          (checked hm run831_4096)
          (checked hm run831_4608)))
      (Segment.append
        (Segment.append
          (checked hm run831_5120)
          (checked hm run831_5632))
        (Segment.append
          (checked hm run831_6144)
          (checked hm run831_6656)))))
  exact close (by decide) (empty row831 3099403 512) loop (by decide) hk

private theorem cover834 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row834, t.Hit k := by
  have hm : divides 5763691 row834 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (checked hm run834_0)
      (Segment.append
        (checked hm run834_512)
        (checked hm run834_1024)))
    (Segment.append
      (Segment.append
        (checked hm run834_1536)
        (checked hm run834_2048))
      (Segment.append
        (checked hm run834_2560)
        (checked hm run834_3072))))
  exact close (by decide) (empty row834 5763691 512) loop (by decide) hk

private theorem cover837 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row837, t.Hit k := by
  have hm : divides 5899627 row837 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run837_0)
                (checked hm run837_512))
              (Segment.append
                (checked hm run837_1024)
                (Segment.append
                  (checked hm run837_1536)
                  (checked hm run837_2048))))
            (Segment.append
              (Segment.append
                (checked hm run837_2560)
                (checked hm run837_3072))
              (Segment.append
                (checked hm run837_3584)
                (Segment.append
                  (checked hm run837_4096)
                  (checked hm run837_4608)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run837_5120)
                (checked hm run837_5632))
              (Segment.append
                (checked hm run837_6144)
                (Segment.append
                  (checked hm run837_6656)
                  (checked hm run837_7168))))
            (Segment.append
              (Segment.append
                (checked hm run837_7680)
                (checked hm run837_8192))
              (Segment.append
                (checked hm run837_8704)
                (Segment.append
                  (checked hm run837_9216)
                  (checked hm run837_9728))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run837_10240)
                (checked hm run837_10752))
              (Segment.append
                (checked hm run837_11264)
                (Segment.append
                  (checked hm run837_11776)
                  (checked hm run837_12288))))
            (Segment.append
              (Segment.append
                (checked hm run837_12800)
                (checked hm run837_13312))
              (Segment.append
                (checked hm run837_13824)
                (Segment.append
                  (checked hm run837_14336)
                  (checked hm run837_14848)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run837_15360)
                (checked hm run837_15872))
              (Segment.append
                (checked hm run837_16384)
                (Segment.append
                  (checked hm run837_16896)
                  (checked hm run837_17408))))
            (Segment.append
              (Segment.append
                (checked hm run837_17920)
                (checked hm run837_18432))
              (Segment.append
                (checked hm run837_18944)
                (Segment.append
                  (checked hm run837_19456)
                  (checked hm run837_19968)))))))
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run837_20480)
                (checked hm run837_20992))
              (Segment.append
                (checked hm run837_21504)
                (Segment.append
                  (checked hm run837_22016)
                  (checked hm run837_22528))))
            (Segment.append
              (Segment.append
                (checked hm run837_23040)
                (checked hm run837_23552))
              (Segment.append
                (checked hm run837_24064)
                (Segment.append
                  (checked hm run837_24576)
                  (checked hm run837_25088)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run837_25600)
                (checked hm run837_26112))
              (Segment.append
                (checked hm run837_26624)
                (Segment.append
                  (checked hm run837_27136)
                  (checked hm run837_27648))))
            (Segment.append
              (Segment.append
                (checked hm run837_28160)
                (checked hm run837_28672))
              (Segment.append
                (checked hm run837_29184)
                (Segment.append
                  (checked hm run837_29696)
                  (checked hm run837_30208))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run837_30720)
                (checked hm run837_31232))
              (Segment.append
                (checked hm run837_31744)
                (Segment.append
                  (checked hm run837_32256)
                  (checked hm run837_32768))))
            (Segment.append
              (Segment.append
                (checked hm run837_33280)
                (checked hm run837_33792))
              (Segment.append
                (checked hm run837_34304)
                (Segment.append
                  (checked hm run837_34816)
                  (checked hm run837_35328)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run837_35840)
                (checked hm run837_36352))
              (Segment.append
                (checked hm run837_36864)
                (Segment.append
                  (checked hm run837_37376)
                  (checked hm run837_37888))))
            (Segment.append
              (Segment.append
                (checked hm run837_38400)
                (checked hm run837_38912))
              (Segment.append
                (checked hm run837_39424)
                (Segment.append
                  (checked hm run837_39936)
                  (checked hm run837_40448))))))))
    (Segment.append
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run837_40960)
                (checked hm run837_41472))
              (Segment.append
                (checked hm run837_41984)
                (Segment.append
                  (checked hm run837_42496)
                  (checked hm run837_43008))))
            (Segment.append
              (Segment.append
                (checked hm run837_43520)
                (checked hm run837_44032))
              (Segment.append
                (checked hm run837_44544)
                (Segment.append
                  (checked hm run837_45056)
                  (checked hm run837_45568)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run837_46080)
                (checked hm run837_46592))
              (Segment.append
                (checked hm run837_47104)
                (Segment.append
                  (checked hm run837_47616)
                  (checked hm run837_48128))))
            (Segment.append
              (Segment.append
                (checked hm run837_48640)
                (checked hm run837_49152))
              (Segment.append
                (checked hm run837_49664)
                (Segment.append
                  (checked hm run837_50176)
                  (checked hm run837_50688))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run837_51200)
                (checked hm run837_51712))
              (Segment.append
                (checked hm run837_52224)
                (Segment.append
                  (checked hm run837_52736)
                  (checked hm run837_53248))))
            (Segment.append
              (Segment.append
                (checked hm run837_53760)
                (checked hm run837_54272))
              (Segment.append
                (checked hm run837_54784)
                (Segment.append
                  (checked hm run837_55296)
                  (checked hm run837_55808)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run837_56320)
                (checked hm run837_56832))
              (Segment.append
                (checked hm run837_57344)
                (Segment.append
                  (checked hm run837_57856)
                  (checked hm run837_58368))))
            (Segment.append
              (Segment.append
                (checked hm run837_58880)
                (checked hm run837_59392))
              (Segment.append
                (checked hm run837_59904)
                (Segment.append
                  (checked hm run837_60416)
                  (checked hm run837_60928)))))))
      (Segment.append
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run837_61440)
                (checked hm run837_61952))
              (Segment.append
                (checked hm run837_62464)
                (Segment.append
                  (checked hm run837_62976)
                  (checked hm run837_63488))))
            (Segment.append
              (Segment.append
                (checked hm run837_64000)
                (checked hm run837_64512))
              (Segment.append
                (checked hm run837_65024)
                (Segment.append
                  (checked hm run837_65536)
                  (checked hm run837_66048)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run837_66560)
                (checked hm run837_67072))
              (Segment.append
                (checked hm run837_67584)
                (Segment.append
                  (checked hm run837_68096)
                  (checked hm run837_68608))))
            (Segment.append
              (Segment.append
                (checked hm run837_69120)
                (checked hm run837_69632))
              (Segment.append
                (checked hm run837_70144)
                (Segment.append
                  (checked hm run837_70656)
                  (checked hm run837_71168))))))
        (Segment.append
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run837_71680)
                (checked hm run837_72192))
              (Segment.append
                (checked hm run837_72704)
                (Segment.append
                  (checked hm run837_73216)
                  (checked hm run837_73728))))
            (Segment.append
              (Segment.append
                (checked hm run837_74240)
                (checked hm run837_74752))
              (Segment.append
                (checked hm run837_75264)
                (Segment.append
                  (checked hm run837_75776)
                  (checked hm run837_76288)))))
          (Segment.append
            (Segment.append
              (Segment.append
                (checked hm run837_76800)
                (checked hm run837_77312))
              (Segment.append
                (checked hm run837_77824)
                (Segment.append
                  (checked hm run837_78336)
                  (checked hm run837_78848))))
            (Segment.append
              (Segment.append
                (checked hm run837_79360)
                (Segment.append
                  (checked hm run837_79872)
                  (checked hm run837_80384)))
              (Segment.append
                (checked hm run837_80896)
                (Segment.append
                  (checked hm run837_81408)
                  (checked hm run837_81920)))))))))
  exact close (by decide) (empty row837 5899627 512) loop (by decide) hk

private theorem cover861 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row861, t.Hit k := by
  have hm : divides 187183 row861 = true := by decide +kernel
  have loop := (checked hm run861_0)
  exact close (by decide) (empty row861 187183 512) loop (by decide) hk

private theorem cover864 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row864, t.Hit k := by
  have hm : divides 6193963 row864 = true := by decide +kernel
  have loop := (Segment.append
    (Segment.append
      (Segment.append
        (Segment.append
          (checked hm run864_0)
          (checked hm run864_512))
        (Segment.append
          (checked hm run864_1024)
          (checked hm run864_1536)))
      (Segment.append
        (Segment.append
          (checked hm run864_2048)
          (checked hm run864_2560))
        (Segment.append
          (checked hm run864_3072)
          (Segment.append
            (checked hm run864_3584)
            (checked hm run864_4096)))))
    (Segment.append
      (Segment.append
        (Segment.append
          (checked hm run864_4608)
          (checked hm run864_5120))
        (Segment.append
          (checked hm run864_5632)
          (checked hm run864_6144)))
      (Segment.append
        (Segment.append
          (checked hm run864_6656)
          (checked hm run864_7168))
        (Segment.append
          (checked hm run864_7680)
          (Segment.append
            (checked hm run864_8192)
            (checked hm run864_8704))))))
  exact close (by decide) (empty row864 6193963 512) loop (by decide) hk

private theorem cover867 {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ row867, t.Hit k := by
  have hm : divides 3703339 row867 = true := by decide +kernel
  have loop := (checked hm run867_0)
  exact close (by decide) (empty row867 3703339 512) loop (by decide) hk

theorem coverage {x y z k : ℕ} (hx : x < 9) (hy : y < 9) (hz : z < 9)
    (hd : (x%3 = 1 ∧ y%3 = 0 ∧ z%3 = 2) ∨ (x%3 = 2 ∧ y%3 = 0 ∧ z%3 = 1))
    (hk : 2 ≤ k) : ∃ t ∈ table x y z, t.Hit k := by
  rcases hd with hd|hd
  · have hx : x = 1 ∨ x = 4 ∨ x = 7 := by omega
    have hy : y = 0 ∨ y = 3 ∨ y = 6 := by omega
    have hz : z = 2 ∨ z = 5 ∨ z = 8 := by omega
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl
    · exact cover102 hk
    · exact cover105 hk
    · exact cover108 hk
    · exact cover132 hk
    · exact cover135 hk
    · exact cover138 hk
    · exact cover162 hk
    · exact cover165 hk
    · exact cover168 hk
    · exact cover402 hk
    · exact cover405 hk
    · exact cover408 hk
    · exact cover432 hk
    · exact cover435 hk
    · exact cover438 hk
    · exact cover462 hk
    · exact cover465 hk
    · exact cover468 hk
    · exact cover702 hk
    · exact cover705 hk
    · exact cover708 hk
    · exact cover732 hk
    · exact cover735 hk
    · exact cover738 hk
    · exact cover762 hk
    · exact cover765 hk
    · exact cover768 hk
  · have hx : x = 2 ∨ x = 5 ∨ x = 8 := by omega
    have hy : y = 0 ∨ y = 3 ∨ y = 6 := by omega
    have hz : z = 1 ∨ z = 4 ∨ z = 7 := by omega
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl
    · exact cover201 hk
    · exact cover204 hk
    · exact cover207 hk
    · exact cover231 hk
    · exact cover234 hk
    · exact cover237 hk
    · exact cover261 hk
    · exact cover264 hk
    · exact cover267 hk
    · exact cover501 hk
    · exact cover504 hk
    · exact cover507 hk
    · exact cover531 hk
    · exact cover534 hk
    · exact cover537 hk
    · exact cover561 hk
    · exact cover564 hk
    · exact cover567 hk
    · exact cover801 hk
    · exact cover804 hk
    · exact cover807 hk
    · exact cover831 hk
    · exact cover834 hk
    · exact cover837 hk
    · exact cover861 hk
    · exact cover864 hk
    · exact cover867 hk

end BBM.Cubes.SecondDigit
