/- Generated from the 70-word, 22-detector finite programme by Generate.py. -/
import Finite979.ScoreData

namespace Finite979
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem cost_0 : sumPart (costRow 70 Omega O) 0 2 = -36689835443103965456810303295025958400000000 := by decide +kernel

theorem cost_2 : sumPart (costRow 70 Omega O) 2 2 = -391609463686541392122884445177257334720000 := by decide +kernel

theorem cost_4 : sumPart (costRow 70 Omega O) 4 2 = 220629261774725006511040051083995372912640 := by decide +kernel

theorem cost_6 : sumPart (costRow 70 Omega O) 6 2 = 169797257812476231840202262669883555045264 := by decide +kernel

theorem cost_8 : sumPart (costRow 70 Omega O) 8 2 = -206821419606469259483737637076895423720542 := by decide +kernel

theorem cost_10 : sumPart (costRow 70 Omega O) 10 2 = 2131802452611408234697635972428287372800 := by decide +kernel

theorem cost_12 : sumPart (costRow 70 Omega O) 12 2 = 6027934528281872175479847034160170654482 := by decide +kernel

theorem cost_14 : sumPart (costRow 70 Omega O) 14 2 = 772397475085888289874410817043052680000000 := by decide +kernel

theorem cost_16 : sumPart (costRow 70 Omega O) 16 2 = -14343836763807244765012310442337365264384 := by decide +kernel

theorem cost_18 : sumPart (costRow 70 Omega O) 18 2 = -2961236244600904645874271160656768299904 := by decide +kernel

theorem cost_20 : sumPart (costRow 70 Omega O) 20 2 = 3054167865232798053356293696181266219315200 := by decide +kernel

theorem cost_22 : sumPart (costRow 70 Omega O) 22 2 = -84347781406679490757623205533979024642560 := by decide +kernel

theorem cost_24 : sumPart (costRow 70 Omega O) 24 2 = 6448471411439274250460354615985593479872 := by decide +kernel

theorem cost_26 : sumPart (costRow 70 Omega O) 26 2 = 561981295431638164416689260370636140569600 := by decide +kernel

theorem cost_28 : sumPart (costRow 70 Omega O) 28 2 = 2956519184956322605598963430613187729280000 := by decide +kernel

theorem cost_30 : sumPart (costRow 70 Omega O) 30 2 = -14451521085023754349943003593548548184192 := by decide +kernel

theorem cost_32 : sumPart (costRow 70 Omega O) 32 2 = 166210348683213640888691026853792368846848 := by decide +kernel

theorem cost_34 : sumPart (costRow 70 Omega O) 34 2 = 690821593039584026876652175111332764736000 := by decide +kernel

theorem cost_36 : sumPart (costRow 70 Omega O) 36 2 = 1948745296913796199407425688942950512224000 := by decide +kernel

theorem cost_38 : sumPart (costRow 70 Omega O) 38 2 = -31239218824300619994263080468078093748736 := by decide +kernel

theorem cost_40 : sumPart (costRow 70 Omega O) 40 2 = 51728768899477245747086314647191155904640 := by decide +kernel

theorem cost_42 : sumPart (costRow 70 Omega O) 42 2 = 211539534885072065233375149622939608384000 := by decide +kernel

theorem cost_44 : sumPart (costRow 70 Omega O) 44 2 = 867781340196180039193265320482707599641600 := by decide +kernel

theorem cost_46 : sumPart (costRow 70 Omega O) 46 2 = -51807284341590001725369793884050680837248 := by decide +kernel

theorem cost_48 : sumPart (costRow 70 Omega O) 48 2 = 65755847442440424046634685550196701881408 := by decide +kernel

theorem cost_50 : sumPart (costRow 70 Omega O) 50 2 = -72824497606439246210661694623151817856000 := by decide +kernel

theorem cost_52 : sumPart (costRow 70 Omega O) 52 2 = -54767343461253294894405459881029933593600 := by decide +kernel

theorem cost_54 : sumPart (costRow 70 Omega O) 54 2 = 79323030182913092565600430424009268864000 := by decide +kernel

theorem cost_56 : sumPart (costRow 70 Omega O) 56 2 = -47749702141716372368790733301640224486400 := by decide +kernel

theorem cost_58 : sumPart (costRow 70 Omega O) 58 2 = 9983077406160386018659980274203668928000 := by decide +kernel

theorem cost_60 : sumPart (costRow 70 Omega O) 60 2 = -360590746237623841720677097601207808000000 := by decide +kernel

theorem cost_62 : sumPart (costRow 70 Omega O) 62 2 = -25679687162222568592745901482143334400000 := by decide +kernel

theorem cost_64 : sumPart (costRow 70 Omega O) 64 2 = -593351944365492778542199607556879206400000 := by decide +kernel

theorem cost_66 : sumPart (costRow 70 Omega O) 66 2 = -593817308878941468261700078432329216000000 := by decide +kernel

theorem cost_68 : sumPart (costRow 70 Omega O) 68 2 = -412620713792678528213040488139872256000000 := by decide +kernel

theorem cost_checked : sumPart (costRow 70 Omega O) 0 70 = -27806829762374328197223603975887096038113212 :=
  (sum_join (sum_join (sum_join (sum_join (sum_join cost_0 cost_2) (sum_join cost_4 cost_6)) (sum_join (sum_join cost_8 cost_10) (sum_join cost_12 cost_14))) (sum_join (sum_join (sum_join cost_16 cost_18) (sum_join cost_20 cost_22)) (sum_join (sum_join cost_24 cost_26) (sum_join cost_28 (sum_join cost_30 cost_32))))) (sum_join (sum_join (sum_join (sum_join cost_34 cost_36) (sum_join cost_38 cost_40)) (sum_join (sum_join cost_42 cost_44) (sum_join cost_46 (sum_join cost_48 cost_50)))) (sum_join (sum_join (sum_join cost_52 cost_54) (sum_join cost_56 cost_58)) (sum_join (sum_join cost_60 cost_62) (sum_join cost_64 (sum_join cost_66 cost_68))))))

end Finite979
